module

public import Joined.Window.Basic
public import Joined.Window.FranklInputs

@[expose] public section

open Finset
open scoped BigOperators

namespace Window

theorem k_le_n {r k n : ℕ} (hr : 0 < r) (hk : r * k ≤ (r - 1) * n) : k ≤ n :=
  Nat.le_of_mul_le_mul_left (hk.trans (Nat.mul_le_mul_right n (Nat.sub_le r 1))) hr

theorem excess_nonnegative {r k n : ℕ} (hr : 0 < r)
    (hk : r * k ≤ (r - 1) * n) : n ≤ r * (n - k) := by
  have hkn := k_le_n hr hk
  rw [Nat.mul_sub_left_distrib]
  have heq : (r - 1) * n + n = r * n := by
    calc
      _ = (r - 1) * n + 1 * n := by simp
      _ = r * n := by rw [← Nat.add_mul, show r - 1 + 1 = r by omega]
  omega

theorem mem_frankl {n k K : ℕ} {M X : Row n} :
    X ∈ FranklLarge.frankl k K M ↔ X.card = k ∧ (M \ X).card ≤ K := by
  simp [FranklLarge.frankl]

/-- The counting argument of Ma/Bridge, in the shared FranklLarge definitions. -/
theorem frankl_admissible {r t k n K : ℕ} {M : Row n} (hM : M.card = t + r * K) :
    FranklLarge.Admissible r t k (FranklLarge.frankl k K M) := by
  refine ⟨fun X hX => (mem_frankl.mp hX).1, ?_⟩
  intro X hX
  let holes := univ.biUnion fun i => M \ X i
  have hsub : holes ⊆ M := fun x hx => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hi).1
  have hcount : holes.card ≤ r * K := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (fun i _ => (mem_frankl.mp (hX i)).2)).trans_eq (by simp)
  have hCommon : M \ holes ⊆ univ.filter fun x => ∀ i, x ∈ X i := by
    intro x hx
    obtain ⟨hxM, hnh⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    by_contra hx
    exact hnh (mem_biUnion.mpr ⟨i, mem_univ _, mem_sdiff.mpr ⟨hxM, hx⟩⟩)
  have hsum := card_sdiff_add_card_eq_card hsub
  exact (by omega : t ≤ (M \ holes).card).trans (card_le_card hCommon)

theorem star_eq_frankl {n k : ℕ} (T : Row n) :
    UniformCross.fullStar k T = FranklLarge.frankl k 0 T := by
  ext X
  simp [UniformCross.fullStar, mem_frankl, sdiff_eq_empty_iff_subset]

theorem star_conclusion (hStar : Stmt_StarProduct) {r t k n : ℕ}
    (ht : 1 ≤ t) (hr : 100 * t ≤ r) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n) :
    FranklConclusion r t k n := by
  have hrp : 0 < r := by omega
  have hrn : r ≠ 0 := hrp.ne'
  have hkn := k_le_n hrp hk
  let S := (n - t).choose (k - t)
  have hprod (F : Family n) (hF : FranklLarge.Admissible r t k F) :
      F.card ^ r ≤ S ^ r ∧
        (F.card ^ r = S ^ r ↔ ∃ T : Row n, T.card = t ∧ F = UniformCross.fullStar k T) := by
    obtain ⟨h₁, h₂⟩ := hStar ht hr htk hk (fun _ => F) (fun _ => hF.1) hF.2
    simp only [prod_const, card_univ, Fintype.card_fin] at h₁ h₂
    exact ⟨h₁, h₂.trans ⟨fun ⟨T, hT, he⟩ => ⟨T, hT, he ⟨0, hrp⟩⟩,
      fun ⟨T, hT, he⟩ => ⟨T, hT, fun _ => he⟩⟩⟩
  let T := initialSegment n t
  let S₀ := UniformCross.fullStar k T
  have hT : T.card = t := card_initialSegment (htk.trans hkn)
  have hAS : FranklLarge.Admissible r t k S₀ := by
    change FranklLarge.Admissible r t k (UniformCross.fullStar k T)
    rw [star_eq_frankl]
    exact frankl_admissible (by simpa using hT)
  have hS : S₀.card = S := by
    have hp := (hprod _ hAS).2.mpr ⟨T, hT, rfl⟩
    exact (Nat.pow_left_injective hrn) hp
  have hbestle : FranklLarge.best r t k n ≤ S := by
    apply Finset.sup_le
    intro K hK
    have hm := (mem_filter.mp hK).2
    have hF : FranklLarge.Admissible r t k
        (FranklLarge.frankl k K (FranklLarge.initial n (t + r * K))) :=
      frankl_admissible (card_initialSegment hm)
    exact (Nat.pow_le_pow_iff_left hrn).mp (hprod _ hF).1
  have hSbest : S₀.card ≤ FranklLarge.best r t k n := by
    change (UniformCross.fullStar k T).card ≤ _
    rw [star_eq_frankl]
    exact Finset.le_sup (f := fun i => (FranklLarge.frankl k i
      (FranklLarge.initial n (t + r * i))).card) (b := 0)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _), by simpa using htk.trans hkn⟩)
  have hbest : FranklLarge.best r t k n = S := le_antisymm hbestle (hS ▸ hSbest)
  refine ⟨⟨S₀, hAS, hS.trans hbest.symm⟩, fun F hF => ⟨?_, ?_⟩⟩
  · rw [hbest]
    exact (Nat.pow_le_pow_iff_left hrn).mp (hprod F hF).1
  · constructor
    · intro he
      have hp : F.card ^ r = S ^ r := by rw [he, hbest]
      obtain ⟨V, hV, hF⟩ := (hprod _ hF).2.mp hp
      exact ⟨0, V, by simpa using hV, hF.trans (star_eq_frankl V), he⟩
    · rintro ⟨_, _, _, _, he⟩
      exact he

def complements {n : ℕ} (F : Family n) : Family n := F.image fun X => Xᶜ

theorem mem_complements {n : ℕ} {F : Family n} {X : Row n} :
    X ∈ complements F ↔ Xᶜ ∈ F := by
  constructor
  · intro h
    obtain ⟨Y, hY, hYX⟩ := mem_image.mp h
    rwa [← hYX, compl_compl]
  · intro h
    exact mem_image.mpr ⟨Xᶜ, h, compl_compl _⟩

theorem card_complements {n : ℕ} (F : Family n) : (complements F).card = F.card := by
  exact card_image_of_injective F compl_injective

theorem admissible_complements {a : Parameters} {k : ℕ} (hd : a.n - k = a.d)
    {F : Family a.n} (hF : FranklLarge.Admissible a.r a.t k F) :
    Admissible a (complements F) := by
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · rw [← hd, ← hF.1 Xᶜ (mem_complements.mp hX), card_compl, Fintype.card_fin, Nat.sub_sub_self]
    simpa using Finset.card_le_univ X
  · simpa only [mem_compl] using hF.2 (fun j => (X j)ᶜ) (fun j => mem_complements.mp (hX j))

theorem shifted_complements {n : ℕ} {F : Family n} (hF : FranklLarge.Shifted F) :
    Shifted (complements F) := by
  intro X x y hX hx hy hxy
  apply mem_complements.mpr
  have h'eq : (rightShift X x y)ᶜ = insert x ((Xᶜ).erase y) := by
    ext z
    by_cases hzx : z = x
    · subst z
      simp [rightShift, ne_of_lt hxy]
    · by_cases hzy : z = y
      · subst z
        simp [rightShift, ne_of_gt hxy]
      · simp [rightShift, hzx, hzy]
  rw [h'eq]
  exact hF Xᶜ (mem_complements.mp hX) x y hxy (mem_compl.mpr hy)
    (fun h => (mem_compl.mp h) hx)

theorem complement_block_eq {a : Parameters} {k K : ℕ} (hk : k ≤ a.n)
    (hd : a.n - k = a.d) :
    complements (block a K) = FranklLarge.frankl k K (initialSegment a.n (width a K)) := by
  ext X
  rw [mem_complements, mem_block, mem_frankl, card_compl, Fintype.card_fin, ← hd]
  have heq : Xᶜ ∩ initialSegment a.n (width a K) = initialSegment a.n (width a K) \ X := by
    ext x
    simp [and_comm]
  unfold prefixCount
  rw [heq]
  have hx := Finset.card_le_univ X
  simp only [Fintype.card_fin] at hx
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩

theorem block_bound_of_best {a : Parameters} {k : ℕ} (hk : k ≤ a.n)
    (hd : a.n - k = a.d) (hr : 0 < a.r) {G : Family a.n}
    (hG : FranklLarge.best a.r a.t k a.n ≤ G.card) :
    DominatesBlocks a (complements G) := by
  intro K hK
  have hKi : K ≤ a.n := by
    have hineq : 1 * K ≤ a.r * K := Nat.mul_le_mul_right K hr
    unfold width at hK
    omega
  have hi : K ∈ (range (a.n + 1)).filter (fun i => a.t + a.r * i ≤ a.n) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hKi), hK⟩
  have hle := Finset.le_sup (f := fun i => (FranklLarge.frankl k i
    (FranklLarge.initial a.n (a.t + a.r * i))).card) hi
  rw [card_complements, ← card_complements (block a K), complement_block_eq hk hd]
  exact hle.trans hG

theorem frankl_of_complement_block {a : Parameters} {k : ℕ} (hk : k ≤ a.n)
    (hd : a.n - k = a.d) {G : Family a.n} (hG : IsBlock a (complements G)) :
    FranklLarge.IsFrankl a.r a.t k G := by
  obtain ⟨K, hm, hK⟩ := hG
  refine ⟨K, initialSegment a.n (width a K), card_initialSegment hm, ?_⟩
  rw [← complement_block_eq hk hd, ← hK]
  ext X
  simp only [mem_complements, compl_compl]

end Window
