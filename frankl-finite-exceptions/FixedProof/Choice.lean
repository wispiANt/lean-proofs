module

public import FixedProof.Taylor
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Curved
noncomputable section
open Real

theorem slope_lower {l D : ℝ} (hl : 0 ≤ l) (hd : 8*l ≤ D) (x : ℝ) :
    2*l*(|x|+1) ≤ slope D x := by
  have hx : |x| ≤ √(1+x^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h1 : 1 ≤ √(1+x^2) := Real.one_le_sqrt.mpr (by nlinarith)
  unfold slope
  linarith [mul_le_mul_of_nonneg_left hx hl, mul_le_mul_of_nonneg_left h1 hl,
    mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (1+x^2))]

/-- A single choice works for every λ ≥ m > 0. The extra cap allows
the independent constraint coming from the auxiliary Gaussian densities. -/
theorem choose_kappa {m D cap : ℝ} (hm : 0 < m) (hd : 0 ≤ D) (hc : 0 < cap) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ cap ∧ κ ≤ 1/4 ∧ ∀ l : ℝ, m ≤ l → ∀ x : ℝ,
      κ * exp (-2*l*x^2) ≤ weight l x * (exp (-slope D x/2)/4) := by
  let K := D/2 + D^2/(16*m)
  let κ := min cap (exp (-K)/4)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨κ, by unfold κ; positivity, min_le_left _ _, ?_, ?_⟩
  · exact le_trans (min_le_right _ _) (by
      linarith [exp_le_one_iff.mpr (show -K ≤ 0 by linarith)])
  intro l hl x
  have hroot : √(1+x^2) ≤ 1+|x| := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩
  have hquad : D/2 * |x| - m*x^2 ≤ D^2/(16*m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (D - 4*m*|x|), congrArg (fun z : ℝ => m^2*z) (sq_abs x)]
  have hex : -K + -2*l*x^2 ≤ -l*x^2/2 + -slope D x/2 := by
    unfold slope K
    linarith [mul_le_mul_of_nonneg_left hroot hd, mul_le_mul_of_nonneg_right hl (sq_nonneg x),
      mul_nonneg hm.le (sq_nonneg x)]
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right cap (exp (-K)/4))
    (exp_pos _).le) ?_
  unfold weight
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← exp_add, ← exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr hex) (by norm_num)
end
end Curved

