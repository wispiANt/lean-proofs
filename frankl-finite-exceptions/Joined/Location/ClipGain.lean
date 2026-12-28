module

public import Mathlib.Tactic

@[expose] public section

namespace Location

open Finset

/-- Twice the covariance, expressed using two independent ranks. This expression
also makes sense before the rank weights are normalized. -/
noncomputable def rankPairSum (S : Finset ℕ) (p f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, p i * p j * (f i - f j) * (g i - g j)

theorem rankPairSum_eq_covariance (S : Finset ℕ) (p f g : ℕ → ℝ)
    (hp : ∑ k ∈ S, p k = 1) :
    rankPairSum S p f g =
      2 * ((∑ k ∈ S, p k * (f k * g k)) -
        (∑ k ∈ S, p k * f k) * (∑ k ∈ S, p k * g k)) := by
  unfold rankPairSum
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S,
        ((p i * (f i * g i) * p j - (p i * f i) * (p j * g j)) +
          (p i * (p j * (f j * g j)) - (p i * g i) * (p j * f j))) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp, mul_one, one_mul]
      ring

private theorem monotone_rank_pair {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (i j : ℕ) : 0 ≤ (f i - f j) * (g i - g j) := by
  rcases le_total i j with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
  · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))

/-- The end likelihood may be compared with the rank only on a central band.
The missing rank covariance is charged by its pair sum outside that band. The
left-end comparison uses the negative of its decreasing likelihood. -/
theorem rankPairSum_end_gain (S band : Finset ℕ) (p W R : ℕ → ℝ) (a : ℝ)
    (hp : ∀ k ∈ S, 0 ≤ p k) (hW : Monotone W) (hR : Monotone R)
    (hslope : ∀ i ∈ band, ∀ j ∈ band, i ≤ j →
      a * ((j : ℝ) - i) ≤ R j - R i) :
    a * (rankPairSum S p W (fun k => k) -
      (∑ i ∈ S, ∑ j ∈ S, if i ∈ band ∧ j ∈ band then 0 else
        p i * p j * (W i - W j) * ((i : ℝ) - j))) ≤ rankPairSum S p W R := by
  unfold rankPairSum
  simp only [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have hweight := mul_nonneg (hp i hi) (hp j hj)
  by_cases hband : i ∈ band ∧ j ∈ band
  · rw [ite_eq_left hband, sub_zero]
    rcases le_total i j with hij | hji
    · have h := mul_le_mul_of_nonneg_left (hslope i hband.1 j hband.2 hij)
        (mul_nonneg hweight (sub_nonneg.mpr (hW hij)))
      convert h using 1 <;> ring
    · have h := mul_le_mul_of_nonneg_left (hslope j hband.2 i hband.1 hji)
        (mul_nonneg hweight (sub_nonneg.mpr (hW hji)))
      convert h using 1
      ring
  · rw [ite_eq_right hband, sub_self, mul_zero, mul_assoc]
    exact mul_nonneg hweight (monotone_rank_pair hW hR i j)

/-- An atom at zero and a likelihood jump above zero control the mean test
increment in the extreme cell. We keep both orders of the pair explicitly. -/
theorem rankPairSum_atom_gain (S : Finset ℕ) (p W R : ℕ → ℝ) (a : ℝ)
    (h0 : 0 ∈ S) (hp : ∀ k ∈ S, 0 ≤ p k) (hW : Monotone W) (hR : Monotone R)
    (hjump : ∀ k ∈ S, 0 < k → a ≤ R k - R 0) :
    2 * p 0 * a * (∑ k ∈ S, p k * (W k - W 0)) ≤ rankPairSum S p W R := by
  let term := fun i j : ℕ => p i * p j * (W i - W j) * (R i - R j)
  have hnonneg (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) : 0 ≤ term i j := by
    dsimp [term]
    rw [mul_assoc (p i * p j)]
    exact mul_nonneg (mul_nonneg (hp i hi) (hp j hj)) (monotone_rank_pair hW hR i j)
  have hrow : p 0 * a * (∑ j ∈ S, p j * (W j - W 0)) ≤ ∑ j ∈ S, term 0 j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    by_cases hj0 : j = 0
    · simp [hj0, term]
    · have h := mul_le_mul_of_nonneg_left (hjump j hj (Nat.pos_of_ne_zero hj0))
          (mul_nonneg (mul_nonneg (hp 0 h0) (hp j hj)) (sub_nonneg.mpr (hW (Nat.zero_le j))))
      calc
        _ = p 0 * p j * (W j - W 0) * a := by ring
        _ ≤ _ := h
        _ = term 0 j := by dsimp [term]; ring
  have hsym (i j : ℕ) : term i j = term j i := by
    dsimp [term]
    ring
  have hz : term 0 0 = 0 := by simp [term]
  have hcol : (∑ i ∈ S.erase 0, term i 0) ≤ ∑ i ∈ S.erase 0, ∑ j ∈ S, term i j := by
    apply sum_le_sum
    intro i hi
    exact single_le_sum (fun j hj => hnonneg i j (mem_of_mem_erase hi) hj) h0
  have hsame : (∑ i ∈ S.erase 0, term i 0) = ∑ j ∈ S, term 0 j := by
    calc
      _ = ∑ i ∈ S.erase 0, term 0 i := sum_congr rfl (fun i _ => hsym i 0)
      _ = _ := by rw [← sum_erase_add S _ h0, hz, add_zero]
  change _ ≤ ∑ i ∈ S, ∑ j ∈ S, term i j
  calc
    _ ≤ (∑ i ∈ S.erase 0, ∑ j ∈ S, term i j) + ∑ j ∈ S, term 0 j := by
      rw [hsame] at hcol
      linarith only [hrow, hcol]
    _ = _ := sum_erase_add S _ h0

end Location
