module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace Location

/-- The second inequality in the prefix comparison of §19.1, with its exact
squared slack. -/
theorem prefix_budget_gap (A B x : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : x ∈ Set.Icc 0 1) :
    (A * (1 - x) + B * x)^2 -
        (2 * Real.sqrt (A * B * (x * (1 - x))))^2 =
      (A * (1 - x) - B * x)^2 := by
  have hnonneg : 0 ≤ A * B * (x * (1 - x)) :=
    mul_nonneg (mul_nonneg hA hB) (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
  rw [mul_pow, Real.sq_sqrt hnonneg]
  ring

theorem prefix_budget (A B x : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : x ∈ Set.Icc 0 1) :
    2 * Real.sqrt (A * B * (x * (1 - x))) ≤ A * (1 - x) + B * x := by
  have hright := add_nonneg (mul_nonneg hA (sub_nonneg.mpr hx.2)) (mul_nonneg hB hx.1)
  have hleft := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    (Real.sqrt_nonneg (A * B * (x * (1 - x))))
  have hgap := prefix_budget_gap A B x hA hB hx
  have hsquare : (2 * Real.sqrt (A * B * (x * (1 - x))))^2 ≤
      (A * (1 - x) + B * x)^2 := by
    linarith [sq_nonneg (A * (1 - x) - B * x)]
  exact (sq_le_sq₀ hleft hright).mp hsquare

/-- Equality singles out the width fraction used in §19.1. -/
theorem prefix_budget_eq_iff (A B x : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hx : x ∈ Set.Icc 0 1) :
    2 * Real.sqrt (A * B * (x * (1 - x))) = A * (1 - x) + B * x ↔
      x = A / (A + B) := by
  have hright := add_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hx.2)) (mul_nonneg hB.le hx.1)
  have hleft := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    (Real.sqrt_nonneg (A * B * (x * (1 - x))))
  have hgap := prefix_budget_gap A B x hA.le hB.le hx
  have hab : 0 < A + B := add_pos hA hB
  constructor
  · intro heq
    rw [heq, sub_self, eq_comm, sq_eq_zero_iff] at hgap
    apply (eq_div_iff hab.ne').2
    nlinarith only [hgap]
  · intro heq
    have hmul := (eq_div_iff hab.ne').1 heq
    have hz : A * (1 - x) - B * x = 0 := by nlinarith only [hmul]
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hgap
    have hsq := sub_eq_zero.mp hgap
    exact le_antisymm (prefix_budget A B x hA.le hB.le hx)
      ((sq_le_sq₀ hright hleft).mp hsq.le)

end Location
