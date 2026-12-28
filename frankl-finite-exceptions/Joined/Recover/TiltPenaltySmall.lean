module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

namespace Window.Recover

/-- Converting a nearly saturated exponential upper bound to a small
tilt penalty. -/
theorem tilt_penalty_small {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (he' : e ≤ 1/8)
    (h : 1-e ≤ Real.exp e*Real.exp (-x)+e) :
    x ≤ 8*e := by
  have hExp : Real.exp e ≤ 1+2*e := by
    have hR := (le_abs_self (Real.exp e-1-e)).trans
      (Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg he]; linarith only [he']))
    have heSq := mul_le_mul_of_nonneg_left (show e ≤ 1 by linarith only [he']) he
    nlinarith only [hR,heSq]
  have hInv : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos x) (show 0 < 1+x by linarith only [hx])).mpr
      (by linarith only [Real.add_one_le_exp x])
  have hMul := mul_le_mul hExp hInv (Real.exp_pos _).le
    (show 0 ≤ 1+2*e by positivity)
  rw [← mul_div_assoc,mul_one] at hMul
  have he'' : 1-2*e ≤ (1+2*e)/(1+x) := by linarith only [h,hMul]
  have hCross := (le_div_iff₀ (show 0 < 1+x by positivity)).mp he''
  have hh := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ 1-2*e by linarith only [he']) hx
  nlinarith only [hCross,hh]

end Window.Recover
