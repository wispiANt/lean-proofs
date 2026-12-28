module

public import Joined.EntropyDensityPair
public import Joined.SliceExtension

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowCompare

variable {α : Type*} [DecidableEq α]

private theorem expect_offDiag_eq_nested (S : Finset α) (hS : 2 ≤ S.card) (f : α × α → ℝ) :
    (𝔼 z ∈ S.offDiag, f z) = 𝔼 x ∈ S, 𝔼 y ∈ S.erase x, f (x, y) := by
  have hcard : (S.offDiag.card : ℝ) = (S.card : ℝ) * (S.card - 1) := by
    rw [offDiag_card, Nat.cast_sub (by nlinarith : S.card ≤ S.card * S.card), Nat.cast_mul]
    ring
  rw [expect_eq_sum_div_card, sum_offDiag_erase, expect_eq_sum_div_card, hcard, mul_comm (↑S.card : ℝ) (↑S.card - 1), div_mul_eq_div_div]
  rw [sum_div]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [expect_eq_sum_div_card, card_erase_of_mem hx, Nat.cast_sub (by omega), Nat.cast_one]

private theorem insert_mem_upper {M X : Finset α} {k : ℕ}
    (hX : X ∈ M.powersetCard k) {x : α} (hx : x ∈ M \ X) :
    insert x X ∈ M.powersetCard (k + 1) := by
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
  obtain ⟨hxM,hxX⟩ := mem_sdiff.mp hx
  exact mem_powersetCard.mpr ⟨insert_subset hxM hsub, by rw [card_insert_of_notMem hxX,hcard]⟩

private theorem sdiff_insert_eq (M X : Finset α) (x : α) :
    M \ insert x X = (M \ X).erase x := by
  ext y
  simp [and_comm, and_left_comm, not_or]

set_option maxHeartbeats 200000 in
/-- Convexity in the rank of the entropy of a downward-consistent slice density. -/
theorem slice_entropy_convex (M : Finset α) (j : ℕ) (hj : j + 2 ≤ M.card)
    (g₀ g₁ g₂ : Finset α → ℝ) (h₂ : ∀ X ∈ M.powersetCard (j + 2), 0 ≤ g₂ X)
    (h₁ : ∀ X ∈ M.powersetCard (j + 1), g₁ X = 𝔼 x ∈ M \ X, g₂ (insert x X))
    (h₀ : ∀ X ∈ M.powersetCard j, g₀ X = 𝔼 x ∈ M \ X, g₁ (insert x X)) :
    2 * smean M (j+1) (fun X => entropyDensity (g₁ X)) ≤
      smean M (j+2) (fun X => entropyDensity (g₂ X)) +
        smean M j (fun X => entropyDensity (g₀ X)) := by
  let Hᵢ (X : Finset α) := 𝔼 x ∈ M \ X, entropyDensity (g₁ (insert x X))
  let Hⱼ (X : Finset α) := 𝔼 x ∈ M \ X, 𝔼 y ∈ M \ insert x X,
    entropyDensity (g₂ (insert y (insert x X)))
  have hlocal (X : Finset α) (hX : X ⊆ M) (hc : X.card = j) :
      2 * Hᵢ X ≤ Hⱼ X + entropyDensity (g₀ X) := by
    let S := M \ X
    have hs : 2 ≤ S.card := by dsimp [S]; rw [card_sdiff_of_subset hX, hc]; omega
    have hX' : X ∈ M.powersetCard j := mem_powersetCard.mpr ⟨hX, hc⟩
    let f (z : α × α) := g₂ (insert z.2 (insert z.1 X))
    have hf (z : α × α) (hz : z ∈ S.offDiag) : 0 ≤ f z := by
      obtain ⟨hza,hzb,hne⟩ := mem_offDiag.mp hz
      have hm : z.2 ∈ M \ insert z.1 X := by
        rw [sdiff_insert_eq]
        exact mem_erase.mpr ⟨hne.symm, hzb⟩
      exact h₂ _ (insert_mem_upper (insert_mem_upper hX' hza) hm)
    have hsymm (z : α × α) (_ : z ∈ S.offDiag) : f z.swap = f z := by
      simp only [f, Prod.fst_swap, Prod.snd_swap, insert_comm]
    have hrow (x : α) (hx : x ∈ S) :
        (𝔼 y ∈ S.erase x, f (x,y)) = g₁ (insert x X) := by
      rw [h₁ _ (insert_mem_upper hX' hx), sdiff_insert_eq]
    have hmass : (𝔼 z ∈ S.offDiag, f z) = g₀ X := by
      rw [expect_offDiag_eq_nested S hs f, h₀ _ hX']
      exact expect_congr rfl hrow
    have hh : 2 * (𝔼 x ∈ S, entropyDensity (𝔼 y ∈ S.erase x, f (x,y))) ≤
        (𝔼 z ∈ S.offDiag, entropyDensity (f z)) + entropyDensity (g₀ X) := by
      rw [← hmass]
      exact entropy_density_distinct_pair S hs f hf hsymm
    have hleft : (𝔼 x ∈ S, entropyDensity (𝔼 y ∈ S.erase x, f (x,y))) = Hᵢ X :=
      expect_congr rfl fun x hx => congrArg entropyDensity (hrow x hx)
    have hright : (𝔼 z ∈ S.offDiag, entropyDensity (f z)) = Hⱼ X := by
      rw [expect_offDiag_eq_nested S hs (fun z => entropyDensity (f z))]
      apply expect_congr rfl
      intro x _
      change (𝔼 y ∈ S.erase x, entropyDensity (g₂ (insert y (insert x X)))) =
        𝔼 y ∈ M \ insert x X, entropyDensity (g₂ (insert y (insert x X)))
      rw [sdiff_insert_eq]
    rw [hleft, hright] at hh
    exact hh
  let F (Y : Finset α) := 𝔼 y ∈ M \ Y, entropyDensity (g₂ (insert y Y))
  have hm₁ : smean M j Hᵢ = smean M (j+1) (fun X => entropyDensity (g₁ X)) :=
    smean_extend (V := M) (a := j) (by omega) (fun X => entropyDensity (g₁ X))
  have hm₂ : smean M j Hⱼ = smean M (j+2) (fun X => entropyDensity (g₂ X)) :=
    (smean_extend (V := M) (a := j) (by omega) F).trans
      (smean_extend hj (fun X => entropyDensity (g₂ X)))
  have hh := smean_mono (M := M) (k := j) hlocal
  rw [smean_mul_left, smean_add, hm₁, hm₂] at hh
  exact hh

/-- The downward law with density `f` on the top slice, evaluated by
uniform completion of a fixed subset. -/
noncomputable def completionDensity (M : Finset α) (k : ℕ)
    (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  smean (M \ X) (k - X.card) (fun A => f (X ∪ A))

theorem completion_step {M X : Finset α} {k : ℕ} (hX : X ⊆ M) (hk : k ≤ M.card)
    (h : X.card < k) (f : Finset α → ℝ) :
    completionDensity M k f X =
      𝔼 x ∈ M \ X, completionDensity M k f (insert x X) := by
  let D := M \ X
  let a := k - (X.card + 1)
  have hk' : k - X.card = a + 1 := by dsimp [a]; omega
  have ha : a + 1 ≤ D.card := by rw [← hk', card_sdiff_of_subset hX]; omega
  unfold completionDensity
  rw [hk', ← smean_mark_average ha]
  apply expect_congr rfl
  intro x hx
  rw [sdiff_insert_eq, card_insert_of_notMem (mem_sdiff.mp hx).2]
  apply smean_congr
  intro A _ _
  rw [union_insert, insert_union]

theorem completion_nonnegative {M X : Finset α} {k : ℕ} (hX : X ⊆ M)
    (h : X.card ≤ k) (hk : k ≤ M.card) {f : Finset α → ℝ} (hf : ∀ Y ∈ M.powersetCard k, 0 ≤ f Y) :
    0 ≤ completionDensity M k f X := by
  unfold completionDensity
  rw [← smean_const (a := (0 : ℝ)) (M := M \ X) (k := k - X.card)]
  · apply smean_mono
    intro A hA hc
    have hdis : Disjoint X A := disjoint_left.mpr fun x hx xA => (mem_sdiff.mp (hA xA)).2 hx
    exact hf _ (mem_powersetCard.mpr ⟨union_subset hX (hA.trans sdiff_subset), by
      rw [card_union_of_disjoint hdis, hc, Nat.add_sub_of_le h]⟩)
  · rw [card_sdiff_of_subset hX]
    exact Nat.sub_le_sub_right (by omega : k ≤ M.card) _

theorem completion_entropy_contract (M : Finset α) (k b : ℕ) (hb : b ≤ k) (hk : k ≤ M.card)
    (f : Finset α → ℝ) (hf : ∀ X ∈ M.powersetCard k, 0 ≤ f X) (hf₁ : smean M k f = 1) :
    smean M b (fun X => entropyDensity (completionDensity M k f X)) ≤
      (b : ℝ) / k * smean M k (fun X => entropyDensity (f X)) := by
  let g := completionDensity M k f
  let E (j : ℕ) := smean M j (fun X => entropyDensity (g X))
  let d (j : ℕ) := E (j+1) - E j
  have h0 : E 0 = 0 := by
    have hg : g ∅ = 1 := by simpa only [g, completionDensity, card_empty, Nat.sub_zero,
      sdiff_empty, empty_union] using hf₁
    simp only [E, smean, powersetCard_zero, expect_singleton, hg, entropyDensity,
      Real.log_one, mul_zero]
  have htop : E k = smean M k (fun X => entropyDensity (f X)) := by
    apply smean_congr
    intro X _ hX
    simp [g, completionDensity, hX, smean]
  have hadj (a : ℕ) (ha : a+1 < k) : d a ≤ d (a+1) := by
    have he := slice_entropy_convex M a (by omega) g g g
      (fun X hX => completion_nonnegative (mem_powersetCard.mp hX).1
        (by rw [(mem_powersetCard.mp hX).2]; omega) hk hf)
      (fun X hX => completion_step (mem_powersetCard.mp hX).1 hk
        (by rw [(mem_powersetCard.mp hX).2]; omega) f)
      (fun X hX => completion_step (mem_powersetCard.mp hX).1 hk
        (by rw [(mem_powersetCard.mp hX).2]; omega) f)
    change 2 * E (a+1) ≤ E (a+2) + E a at he
    dsimp [d]
    linarith
  have hmono (i j : ℕ) (hij : i ≤ j) (hjk : j < k) : d i ≤ d j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hadj j hjk)
  have htel (a : ℕ) : (∑ j ∈ range a, d j) = E a := by
    induction a with
    | zero => simpa using h0.symm
    | succ a ih => rw [sum_range_succ, ih]; dsimp [d]; ring
  have hh := entropy_prefix_le hb d hmono
  rw [htel, htel, htop] at hh
  exact hh

end WindowCompare
