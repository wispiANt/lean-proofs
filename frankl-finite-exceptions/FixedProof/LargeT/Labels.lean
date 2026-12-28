module

public import FixedProof.LargeT.Core
public import FixedProof.LargeT.Undo
public import Joined.LargeK.Prefix

@[expose] public section

/-! From families on `Fin n` to families of sets of natural numbers, and back through the shifts. -/
open Finset
namespace LargeT
open LargeK
variable {r n t d m K : ℕ} {E : Family n}

/-- the set of the values -/
def vals (S : PointSet n) : Finset ℕ := S.map Fin.valEmbedding

theorem vals_inj : Function.Injective (vals (n := n)) := map_injective _

theorem mem_vals {S : PointSet n} {z : ℕ} : z ∈ vals S ↔ ∃ h : z < n, (⟨z, h⟩ : Fin n) ∈ S := by
  unfold vals
  rw [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨_, hx, rfl⟩

theorem vals_range (S : PointSet n) : vals S ⊆ range n := fun _ hz => mem_range.mpr (mem_vals.mp hz).1

theorem sz_vals (S : PointSet n) (j : ℕ) : sz j (vals S) = (S.filter fun x => x.val < j).card := by
  unfold sz vals
  rw [← card_map Fin.valEmbedding]; congr 1
  ext z; simp only [mem_inter, mem_map, mem_range, mem_filter]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, h⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h⟩

theorem vals_surj {A : Finset ℕ} (h : A ⊆ range n) : ∃ S : PointSet n, vals S = A := by
  refine ⟨univ.filter fun x => x.val ∈ A, ?_⟩
  ext z; rw [mem_vals]
  constructor
  · rintro ⟨h1, h2⟩; exact (mem_filter.mp h2).2
  · intro hz; exact ⟨mem_range.mp (h hz), mem_filter.mpr ⟨mem_univ _, hz⟩⟩

theorem vals_mem_ball {S : PointSet n} (hS : S.card = d) :
    vals S ∈ ball n d m K ↔ (S ∩ univ.filter fun x => x.val < m).card ≤ K := by
  rw [mem_ball, sz_vals, ← filter_mem_eq_inter]
  simp only [mem_filter, mem_univ, true_and]
  exact and_iff_right (mem_Cn.mpr ⟨vals_range S, by rw [vals, card_map, hS]⟩)

/-- number of sets in a ball, counted on `Fin n` -/
theorem ball_fin : (ball n d m K).card =
    (univ.filter fun S : PointSet n => S.card = d ∧ (S ∩ univ.filter fun x => x.val < m).card ≤ K).card := by
  rw [← card_image_of_injective _ vals_inj]; congr 1
  ext A; rw [mem_image]
  constructor
  · intro hA
    obtain ⟨S, rfl⟩ := vals_surj (mem_Cn.mp (mem_ball.mp hA).1).1
    have hS : S.card = d := by have := (mem_Cn.mp (mem_ball.mp hA).1).2; rwa [vals, card_map] at this
    exact ⟨S, mem_filter.mpr ⟨mem_univ _, hS, (vals_mem_ball hS).mp hA⟩, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hS
    exact (vals_mem_ball h1).mpr h2

theorem rows_vals (ht : t ≤ n) (hE : ∀ S ∈ E, S.card = d) (hR : Right E) (hu : UnionBound (n - t) (fun _ : Fin r => E)) :
    Rows n t d (fun _ : Fin r => E.image vals) := by
  refine ⟨fun _ A hA => ?_, fun A hA => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    exact mem_Cn.mpr ⟨vals_range S, by rw [vals, card_map, hE S hS]⟩
  · choose X hX hXA using fun i => mem_image.mp (hA i)
    obtain ⟨h, hh, hc⟩ := prefix_of_right (fun _ : Fin r => hR) hu X hX
    have e : ∀ i, sz (n - h) (A i) = (X i \ suffix n h).card := fun i => by
      rw [← hXA i, sz_vals]; congr 1; ext x
      simp only [mem_filter, mem_sdiff, mem_suffix]
      have := x.2
      exact and_congr_right fun _ => by omega
    refine ⟨n - h, Nat.sub_le _ _, ?_⟩
    rw [sum_congr rfl fun i _ => e i]; omega

theorem out_vals (hR : Right E) (m : ℕ) : Out n m (E.image vals) := by
  intro A hA x hx hxm y hym hyn hy
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
  obtain ⟨hxn, hx⟩ := mem_vals.mp hx
  have hy : (⟨y, hyn⟩ : Fin n) ∉ S := fun h => hy (mem_vals.mpr ⟨hyn, h⟩)
  refine mem_image.mpr ⟨_, hR S hS ⟨x, hxn⟩ hx ⟨y, hyn⟩ (by simp only [Fin.mk_lt_mk]; omega) hy, ?_⟩
  unfold vals
  rw [map_insert, map_erase]; rfl

/-- the `d`-sets in `E` are those with at most `K` labels in `V` -/
def IsBall (r t d K : ℕ) (E : Family n) : Prop :=
  ∃ V : PointSet n, V.card = t + r * K ∧ ∀ S : PointSet n, S.card = d → (S ∈ E ↔ (S ∩ V).card ≤ K)

/-- what survives a chain of shifts, and what can be read back -/
theorem chain_back (hr : 3 ≤ r) (ht : 2 ≤ t) (hrd : n + r ≤ r * d + t) (hE : ∀ S ∈ E, S.card = d)
    (hu : UnionBound (n - t) (fun _ : Fin r => E)) {G : Fin r → Family n} (h : Reachable (fun _ => E) G) :
    ∃ G₀ : Family n, G = (fun _ => G₀) ∧ (∀ S ∈ G₀, S.card = d) ∧ UnionBound (n - t) (fun _ : Fin r => G₀) ∧
      G₀.card = E.card ∧ ∀ K, K + 1 ≤ d → d + (t + r * K) ≤ n + K → IsBall r t d K G₀ → IsBall r t d K E := by
  induction h with
  | refl => exact ⟨E, rfl, hE, hu, rfl, fun _ _ _ h => h⟩
  | @next G x y _ hxy ih =>
    obtain ⟨G₀, rfl, h1, h2, h3, h4⟩ := ih
    refine ⟨shift x y G₀, rfl, fun S hS => ?_, h2.shift_all hxy, ?_, fun K hK hdn hB => ?_⟩
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
      rw [card_step]; exact h1 A hA
    · rw [← h3]; exact card_image_of_injOn (step_inj x y G₀)
    · obtain ⟨M, hM, hG⟩ := hB
      obtain ⟨V, hV, hE'⟩ := undo (r := r) (t := t) hxy.ne hr ht hM hK hdn hrd h2 hG
      exact h4 K hK hdn ⟨V, hV.trans hM, hE'⟩

/-- **Theorem A in omission form** -/
theorem omission (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) : ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ E : Family n, (∀ S ∈ E, S.card = d) →
    UnionBound (n - t) (fun _ : Fin r => E) → (∀ K, t + r * K ≤ n → (ball n d (t + r * K) K).card ≤ E.card) →
    ∃ K, t + r * K ≤ n ∧ E.card = (ball n d (t + r * K) K).card ∧ IsBall r t d K E := by
  obtain ⟨T, hT⟩ := shifted_ball r hr hc
  refine ⟨T + 2 + ⌈r / c⌉₊, fun n t d ρ a b w P ht E hE hu hbig => ?_⟩
  have tn : (t:ℝ) ≤ n := by have := P.tn; linarith
  have tn' : t ≤ n := by exact_mod_cast tn
  have hrd : n + r ≤ r * d + t := by
    have h1 : (r:ℝ) / c ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈r / c⌉₊ ≤ t))
    rw [div_le_iff₀ hc] at h1
    have h2 := P.mar
    have h3 : (t:ℝ) * c ≤ c * n := by rw [mul_comm]; gcongr
    have : ((n + r : ℕ) : ℝ) ≤ ((r * d + t : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨G, hreach, hR⟩ := shift_exists (fun _ : Fin r => E)
  obtain ⟨G₀, rfl, g1, g2, g3, g4⟩ := chain_back hr (by omega) hrd hE hu hreach
  have hR := hR ⟨0, by omega⟩
  have hcard : (G₀.image vals).card = E.card := by rw [card_image_of_injective _ vals_inj, g3]
  obtain ⟨K, k1, k2, k3, k4⟩ := hT n t d ρ a b w P (by omega) (G₀.image vals) (rows_vals tn' g1 hR g2) (out_vals hR)
    (fun K hK => by rw [hcard]; exact hbig K hK)
  refine ⟨K, k1, by rw [← k4, hcard], g4 K k2 (by omega) ⟨univ.filter fun x => x.val < t + r * K, ?_, fun S hS => ?_⟩⟩
  · rw [← card_map Fin.valEmbedding]
    have : (univ.filter fun x : Fin n => x.val < t + r * K).map Fin.valEmbedding = range (t + r * K) := by
      ext z; simp only [mem_map, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hz; exact ⟨⟨z, by omega⟩, hz, rfl⟩
    rw [this, card_range]
  · rw [← vals_mem_ball hS, ← k4]
    exact ⟨fun h => mem_image_of_mem _ h, fun h => by
      obtain ⟨S', h1, h2⟩ := mem_image.mp h
      rwa [← vals_inj h2]⟩

end LargeT
