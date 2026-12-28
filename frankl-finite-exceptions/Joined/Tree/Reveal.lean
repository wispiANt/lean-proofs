module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {α : Type*} [DecidableEq α]

/-- Conditional mean of a uniform `k + 1` element sample given that
its next exposed label is `x`. The remaining labels form a uniform
`k` element sample from `A.erase x`. -/
noncomputable def revealMean (A : Finset α) (k : ℕ) (f : Finset α → ℝ)
    (x : α) : ℝ :=
  (∑ T ∈ (A.erase x).powersetCard k, f (insert x T)) /
    ((A.erase x).powersetCard k).card

/-- The transposition coupling in the variance estimate of §25.3(b).
A bound for changing one label transfers to the conditional means
for the next revealed label with the same constant. -/
theorem revealMean_exchange (A : Finset α) (k : ℕ) (f : Finset α → ℝ)
    (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C) {x y : α} (hx : x ∈ A) (hy : y ∈ A)
    (hLip : ∀ T ∈ A.powersetCard (k + 1),
      |f T - f (T.map (Equiv.swap x y).toEmbedding)| ≤ C * |w x - w y|) :
    |revealMean A k f x - revealMean A k f y| ≤ C * |w x - w y| := by
  let e := Equiv.swap x y
  let X := (A.erase x).powersetCard k
  let Y := (A.erase y).powersetCard k
  have hA : A.map e.toEmbedding = A := by
    ext z
    rw [mem_map_equiv]
    change Equiv.swap x y z ∈ A ↔ z ∈ A
    by_cases hz : z = x
    · subst z
      simp [hx, hy]
    by_cases hz' : z = y
    · subst z
      simp [hx, hy]
    rw [Equiv.swap_apply_of_ne_of_ne hz hz']
  have hE : (A.erase x).map e.toEmbedding = A.erase y := by
    rw [map_erase, hA]
    simp [e]
  have hmap : X.map (e.finsetCongr.toEmbedding) = Y := by
    ext T
    rw [mem_map_equiv (f := e.finsetCongr)]
    change T.map e.symm.toEmbedding ∈ X ↔ T ∈ Y
    dsimp only [X, Y]
    rw [mem_powersetCard, mem_powersetCard, card_map]
    constructor
    · rintro ⟨hT, hc⟩
      refine ⟨?_, hc⟩
      have h := (map_subset_map (f := e.toEmbedding)).mpr hT
      rw [hE, map_map] at h
      simpa using h
    · rintro ⟨hT, hc⟩
      refine ⟨?_, hc⟩
      rw [← hE] at hT
      have h := (map_subset_map (f := e.symm.toEmbedding)).mpr hT
      rw [map_map] at h
      simpa using h
  have hcard : X.card = Y.card := by rw [← hmap, card_map]
  have heq (T : Finset α) : insert y (T.map e.toEmbedding) = (insert x T).map e.toEmbedding := by
    rw [map_insert]
    simp [e]
  have hsum : (∑ T ∈ Y, f (insert y T)) =
      ∑ T ∈ X, f ((insert x T).map e.toEmbedding) := by
    rw [← hmap, sum_map]
    exact sum_congr rfl fun T _ => congrArg f (heq T)
  change |(∑ T ∈ X, f (insert x T)) / X.card - (∑ T ∈ Y, f (insert y T)) / Y.card| ≤ _
  have hcardabs : |(X.card : ℝ)| = (X.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [← hcard, hsum, ← sub_div, abs_div, hcardabs, ← sum_sub_distrib]
  by_cases hzero : X.card = 0
  · simpa [hzero] using mul_nonneg hC (abs_nonneg (w x - w y))
  have hpos : 0 < (X.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  rw [div_le_iff₀ hpos]
  calc
    _ ≤ ∑ T ∈ X, |f (insert x T) - f ((insert x T).map e.toEmbedding)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ X, C * |w x - w y| := by
      refine sum_le_sum fun T hT => hLip _ (mem_powersetCard.mpr ⟨?_, ?_⟩)
      · exact insert_subset hx ((mem_powersetCard.mp hT).1.trans (erase_subset _ _))
      · rw [card_insert_of_notMem (fun h => notMem_erase x A ((mem_powersetCard.mp hT).1 h)),
          (mem_powersetCard.mp hT).2]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

end WindowTree
