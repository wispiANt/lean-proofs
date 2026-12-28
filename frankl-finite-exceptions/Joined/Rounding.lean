module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The final centering step of §24.4. After subtracting a common integer
from the anchored integer vector, its mean contributes a separate squared
error. Removing the mean of the small error vector only decreases its energy. -/
theorem rounding_centered_error {ι : Type*} [Fintype ι] [Nonempty ι]
    (coeff residual : ι → ℝ) (integer : ι → ℤ) (anchor : ℝ)
    (hcenter : ∑ i, coeff i = 0)
    (hanchor : ∀ i, coeff i = (integer i : ℝ) + residual i + anchor) :
    ∑ i, (coeff i - integer i)^2 ≤
      (∑ i, residual i^2) + (∑ i, (integer i : ℝ))^2 / Fintype.card ι := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos (α := ι))
  let err : ℝ := ∑ i, residual i
  let total : ℝ := ∑ i, (integer i : ℝ)
  have hsums : total + err + n * anchor = 0 := by
    simp_rw [hanchor, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hcenter
    exact hcenter
  have henergy :
      (∑ i, (coeff i - integer i)^2) =
        (∑ i, residual i^2) + (anchor + anchor) * err + n * anchor^2 := by
    have heach (i : ι) : (coeff i - integer i)^2 =
        residual i^2 + (anchor + anchor) * residual i + anchor^2 := by
      rw [hanchor]
      ring
    simp_rw [heach, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rfl
  rw [henergy]
  have heq : (anchor + anchor) * err + n * anchor^2 = (total^2 - err^2) / n := by
    apply (eq_div_iff hn.ne').mpr
    have h := congrArg (fun x : ℝ => x^2) (show total = -err - n * anchor by linarith)
    nlinarith
  rw [add_assoc, heq]
  apply add_le_add (le_refl _)
  apply div_le_div_of_nonneg_right _ hn.le
  linarith [sq_nonneg err]

end WindowRanks
