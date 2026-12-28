module

public import Mathlib.Tactic

@[expose] public section

namespace Window.Location

open Finset
open scoped BigOperators

/-- Cancel the rank factors that are common to the two laws in (20.2). -/
theorem rank_ratio_quotient (m m' N N' K g j : ℝ)
    (hm : m' - K - j ≠ 0) (hg : g - j ≠ 0) (hk : K + j + 1 ≠ 0)
    (hN : N - g + j + 1 ≠ 0) (hN' : N' - g + j + 1 ≠ 0) :
    (((m - K - j) * (g - j)) / ((K + j + 1) * (N - g + j + 1))) /
      (((m' - K - j) * (g - j)) / ((K + j + 1) * (N' - g + j + 1))) =
      ((m - K - j) / (m' - K - j)) * ((N' - g + j + 1) / (N - g + j + 1)) := by
  field_simp

/-- The weighted likelihood comparison after restricting to the central band
in §20.1. The error involving the offset is kept inside the rank sum. -/
theorem central_reweight {Ω : Type*} (S : Finset Ω) (w w' f offset : Ω → ℝ)
    (a b : ℝ)
    (hRatio : ∀ j ∈ S, |w j - w' j| ≤ w' j * (a + b * |offset j|)) :
    |(∑ j ∈ S, w j * f j) - ∑ j ∈ S, w' j * f j| ≤
      a * (∑ j ∈ S, w' j * |f j|) + b * ∑ j ∈ S, w' j * |offset j| * |f j| := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ S, |w j * f j - w' j * f j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, (a * (w' j * |f j|) + b * (w' j * |offset j| * |f j|)) := by
      apply sum_le_sum
      intro j hj
      rw [← sub_mul, abs_mul]
      calc
        _ ≤ (w' j * (a + b * |offset j|)) * |f j| :=
          mul_le_mul_of_nonneg_right (hRatio j hj) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by simp [sum_add_distrib, mul_sum]

/-- Discrepancy of a signed first-order expansion after normalization. -/
theorem central_normalize_affine {Ω : Type*} (S : Finset Ω) (w offset err : Ω → ℝ)
    (c a : ℝ) :
    |(∑ j ∈ S, w j * (c + a * offset j + err j)) - c * (∑ j ∈ S, w j)| ≤
      |a| * |∑ j ∈ S, w j * offset j| + ∑ j ∈ S, |w j * err j| := by
  have h : (∑ j ∈ S, w j * (c + a * offset j + err j)) - c * (∑ j ∈ S, w j) =
      a * (∑ j ∈ S, w j * offset j) + ∑ j ∈ S, w j * err j := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    have h₁ : (∑ j ∈ S, w j * c) = ∑ j ∈ S, c * w j :=
      sum_congr rfl fun _ _ => mul_comm _ _
    have h₂ : (∑ j ∈ S, w j * (a * offset j)) = ∑ j ∈ S, a * (w j * offset j) :=
      sum_congr rfl fun _ _ => by ring
    rw [h₁, h₂]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (abs_sum_le_sum_abs _ _))

end Window.Location
