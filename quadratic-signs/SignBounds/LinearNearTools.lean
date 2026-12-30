module
public import SignBounds.LinearPower
public import SignBounds.LinearTangent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns.Certificate

theorem series_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : series x ≤ series y := by
  unfold series
  linarith [pow_le_pow_left₀ hx h 2, pow_le_pow_left₀ hx h 3]

private theorem quadratic_nonneg {x a b c : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/512)
    (h0 : 0 ≤ a) (h1 : 0 ≤ a+b/1024) (h2 : 0 ≤ a+b/512+c/512^2) :
    0 ≤ a+b*x+c*x^2 := by
  have h : 0 ≤ 1-512*x := by linarith
  have id : a+b*x+c*x^2 =
      a*(1-512*x)^2 + 2*(a+b/1024)*(512*x)*(1-512*x) +
        (a+b/512+c/512^2)*(512*x)^2 := by ring
  rw [id]
  positivity

theorem near_estimate {J v s q b r m : ℝ}
    (hj : 0 ≤ J) (hs : 0 < s) (hu : s ≤ 1)
    (he : 3+(279/92)*(1-s)/s ≤ 3/v^2)
    (hh : 1-s ≤ 1/512) (hc : J ≤ q+b*(1-s))
    (hq : q + max b 0/512 ≤ 1) (hr : 0 ≤ r)
    (hr' : r ≤ (279/92)*(1-(q+max b 0/512))*series (1-(q+max b 0/512)))
    (h0 : 0 ≤ q^3*r+m-3*q^2*b)
    (h1 : 0 ≤ q^3*r+m-3*q^2*b+(m*r-3*q*b^2)/1024)
    (h2 : 0 ≤ q^3*r+m-3*q^2*b+(m*r-3*q*b^2)/512+(-b^3)/512^2) :
    J ^ ((3:ℝ)/v^2) ≤ q^3 + m*(1-s) := by
  have hx := sub_nonneg.mpr hu
  have ht : J ≤ q + max b 0/512 := by
    apply hc.trans
    have h := mul_le_mul (le_max_left b 0) hh hx (le_max_right b 0)
    linarith
  have hJ := ht.trans hq
  have hl : 1-(q+max b 0/512) ≤ 1-J := by linarith
  have hb : r ≤ (279/92)*((1-J)/s)*series (1-J) := by
    have hle : 1-J ≤ (1-J)/s := by
      rw [le_div_iff₀ hs]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hJ) hu
    have hnn := sub_nonneg.mpr hq
    apply hr'.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hl.trans hle) (by norm_num))
      (series_mono hnn hl) (by unfold series; positivity)
      (by have := sub_nonneg.mpr hJ; positivity)
  have HP := power_estimate hj hJ hs hu he hr hb
  have lo := expPoly_lower (mul_nonneg hx hr)
  have fac := quadratic_nonneg hx hh h0 h1 h2
  apply le_of_mul_le_mul_right _ (show 0 < 1+(1-s)*r by positivity)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (Real.rpow_nonneg hj _)
    _ ≤ _ := HP
    _ ≤ _ := pow_le_pow_left₀ hj hc 3
    _ ≤ _ := by linarith only [mul_nonneg hx fac]

end QuadraticSigns.Certificate
