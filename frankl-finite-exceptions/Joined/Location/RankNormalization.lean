module

public import Mathlib.Tactic
public import Joined.Location.RankTransfer

@[expose] public section

namespace Window.Location

open Finset
open scoped BigOperators

/-- Uniform central likelihood bound from the signed affine expansion. The
first-moment error is the signed first moment of the retained rank law. -/
theorem normalize_rank_likelihood (S : Finset ℤ) (w w' : ℤ → ℝ)
    (R₀ A T e : ℝ) (hR : 0 < R₀) (hT : 0 ≤ T) (he : 0 ≤ e)
    (hw : ∀ j ∈ S, 0 < w' j)
    (hMass : |(∑ j ∈ S, w j) - 1| ≤ e)
    (hMass' : |(∑ j ∈ S, w' j) - 1| ≤ e)
    (hAffine : ∀ j ∈ S, |w j / w' j / R₀ - 1 - (j : ℝ) * A| ≤ T * (j : ℝ)^2)
    (hSmall : e + (|A| * |∑ j ∈ S, w' j * (j : ℝ)| +
      T * ∑ j ∈ S, w' j * (j : ℝ)^2) ≤ 1 / 4) :
    let η := |A| * |∑ j ∈ S, w' j * (j : ℝ)| + T * ∑ j ∈ S, w' j * (j : ℝ)^2
    |R₀ - 1| ≤ 3 * e + 2 * η ∧
    ∀ j ∈ S, |w j / w' j - 1| ≤
      3 * e + 2 * η + 2 * (|A| * |(j : ℝ)| + T * (j : ℝ)^2) := by
  let η := |A| * |∑ j ∈ S, w' j * (j : ℝ)| + T * ∑ j ∈ S, w' j * (j : ℝ)^2
  let err (j : ℤ) := w j / w' j / R₀ - 1 - (j : ℝ) * A
  let M := ∑ j ∈ S, w j
  let M' := ∑ j ∈ S, w' j
  have hwexp (j : ℤ) (hj : j ∈ S) :
      w' j * (1 + A * (j : ℝ) + err j) = w j / R₀ := by
    dsimp [err]
    field_simp [(hw j hj).ne', hR.ne']
    ring
  have hSumErr : (∑ j ∈ S, |w' j * err j|) ≤ T * ∑ j ∈ S, w' j * (j : ℝ)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [abs_mul, abs_of_nonneg (hw j hj).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hAffine j hj) (hw j hj).le
  have hMean : |M / R₀ - M'| ≤ η := by
    have h := central_normalize_affine S w' Int.cast err 1 A
    simp only [one_mul, sum_congr rfl hwexp, ← sum_div] at h
    exact h.trans (add_le_add_right hSumErr _)
  have hGap : |M - R₀ * M'| ≤ R₀ * η := by
    have hId : M - R₀ * M' = R₀ * (M / R₀ - M') := by field_simp
    rw [hId, abs_mul, abs_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left hMean hR.le
  have hη : 0 ≤ η := by
    exact add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg hT (sum_nonneg fun j hj => mul_nonneg (hw j hj).le (sq_nonneg _)))
  have h₀ : R₀ ≤ 2 := by
    have hM' : 1 - e ≤ M' := by linarith [(abs_le.mp hMass').1]
    have hM : M ≤ 1 + e := by linarith [(abs_le.mp hMass).2]
    have hMassGap : R₀ * (1 - e - η) ≤ 1 + e := by
      nlinarith only [(abs_le.mp hGap).1, hM,
        mul_le_mul_of_nonneg_left hM' hR.le]
    have hme : 0 ≤ 1 - e - η - 3 / 4 := by linarith [hSmall]
    have he' : e ≤ 1 / 4 := by linarith [hSmall]
    nlinarith only [hMassGap, mul_nonneg hR.le hme, he']
  have hUniversal : |R₀ - 1| ≤ 3 * e + 2 * η := by
    calc
      _ = |R₀ * (1 - M') + ((R₀ * M' - M) + (M - 1))| := by congr 1; ring
      _ ≤ |R₀ * (1 - M')| + (|R₀ * M' - M| + |M - 1|) :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ R₀ * e + (R₀ * η + e) := by
        rw [abs_mul, abs_of_nonneg hR.le, abs_sub_comm 1 M', abs_sub_comm (R₀ * M') M]
        exact add_le_add (mul_le_mul_of_nonneg_left hMass' hR.le) (add_le_add hGap hMass)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h₀ he, mul_le_mul_of_nonneg_right h₀ hη]
  refine ⟨hUniversal, fun j hj => ?_⟩
  have hIdentity : w j / w' j - 1 = (R₀ - 1) + R₀ * ((j : ℝ) * A + err j) := by
    dsimp [err]
    field_simp [(hw j hj).ne', hR.ne']
    ring
  rw [hIdentity]
  calc
    _ ≤ |R₀ - 1| + |R₀ * ((j : ℝ) * A + err j)| := abs_add_le _ _
    _ ≤ (3 * e + 2 * η) + R₀ * (|A| * |(j : ℝ)| + T * (j : ℝ)^2) := by
      rw [abs_mul, abs_of_nonneg hR.le]
      refine add_le_add hUniversal (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hR.le)
      rw [abs_mul, mul_comm |(j : ℝ)|]
      exact add_le_add le_rfl (hAffine j hj)
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right h₀ (by positivity)) _

end Window.Location
