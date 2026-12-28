module

public import Joined.Location.LeftExtremeRegression
public import Joined.Location.RightExtremeRegression

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- Both extreme-cell gain bounds share the same constant after
restricting the expected end count and the zero-atom likelihood jump. -/
theorem extreme_regression_bound_scale {Y B μ V p e : ℝ}
    (hY : 0 ≤ Y) (hμ₀ : 0 < μ) (hV : 0 ≤ V ∧ V ≤ 1)
    (hp : 1/2 ≤ p) (he : 1/64 ≤ e)
    (h : μ*|B| ≤ √(2*Real.pi)*(Y/(p*e))^(5/6:ℝ)*(momC 6*(V^3+V))^(1/6:ℝ)) :
    |B| ≤ (√(2*Real.pi)*(128*Y)^(5/6:ℝ)*(2*momC 6)^(1/6:ℝ))/μ := by
  have he₀ : 0 < e := by linarith only [he]
  have hp₀ : 0 < p := by linarith only [hp]
  have hpe : 1/128 ≤ p*e := by
    have h' := mul_le_mul hp he (by norm_num : (0:ℝ) ≤ 1/64) hp₀.le
    nlinarith only [h']
  have hY' : Y/(p*e) ≤ 128*Y := by
    have h' := div_le_div_of_nonneg_left hY (by norm_num : (0:ℝ)<1/128) hpe
    exact h'.trans_eq (by ring)
  have hV' : V^3+V ≤ 2 := by
    have hh : V^3 ≤ (1:ℝ)^3 := pow_le_pow_left₀ hV.1 hV.2 _
    norm_num at hh
    linarith only [hh,hV.2]
  have hMom : momC 6*(V^3+V) ≤ 2*momC 6 := by
    simpa only [mul_comm (momC 6) 2] using mul_le_mul_of_nonneg_left hV' (momC_pos 6).le
  have hm₀ : 0 ≤ momC 6*(V^3+V) :=
    mul_nonneg (momC_pos 6).le (add_nonneg (pow_nonneg hV.1 _) hV.1)
  have hY₀ := div_nonneg hY (mul_nonneg hp₀.le he₀.le)
  have hYexp := Real.rpow_le_rpow hY₀ hY' (by norm_num : (0:ℝ) ≤ 5/6)
  have hVexp := Real.rpow_le_rpow hm₀ hMom (by norm_num : (0:ℝ) ≤ 1/6)
  apply (le_div_iff₀ hμ₀).2
  rw [mul_comm]
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hYexp (Real.sqrt_nonneg _)) hVexp
    (Real.rpow_nonneg hm₀ _) (by positivity))

end Window.Location
