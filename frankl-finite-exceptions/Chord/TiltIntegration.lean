module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set MeasureTheory

namespace Chord

theorem weighted_integral_derivative_le {a b : ℝ} (hab : a ≤ b)
    {w w' K K' H H' : ℝ → ℝ}
    (hw : ContinuousOn w (uIcc a b)) (hK : ContinuousOn K (uIcc a b))
    (hH : ContinuousOn H (uIcc a b))
    (hdw : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hdK : ∀ x ∈ Ioo a b, HasDerivAt K (K' x) x)
    (hdH : ∀ x ∈ Ioo a b, HasDerivAt H (H' x) x)
    (hiw : IntervalIntegrable w' volume a b)
    (hiK : IntervalIntegrable K' volume a b)
    (hiH : IntervalIntegrable H' volume a b)
    (hmono : ∀ x ∈ Ioo a b, w' x ≤ 0)
    (hle : ∀ x ∈ Icc a b, K x ≤ H x)
    (hwb : 0 ≤ w b) :
    (∫ x in a..b, w x*K' x) ≤ (∫ x in a..b, w x*H' x) + w a*(H a-K a) := by
  have hIbK := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hw hK
    (by simpa only [min_eq_left hab, max_eq_right hab] using hdw)
    (by simpa only [min_eq_left hab, max_eq_right hab] using hdK) hiw hiK
  have hIbH := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hw hH
    (by simpa only [min_eq_left hab, max_eq_right hab] using hdw)
    (by simpa only [min_eq_left hab, max_eq_right hab] using hdH) hiw hiH
  have hint : (∫ x in a..b, w' x*H x) ≤ ∫ x in a..b, w' x*K x := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab
      (hiw.mul_continuousOn hH) (hiw.mul_continuousOn hK)
    intro x hx
    exact mul_le_mul_of_nonpos_left (hle x ⟨hx.1.le, hx.2.le⟩) (hmono x hx)
  change (∫ x in a..b, w x * K' x) = _ at hIbK
  change (∫ x in a..b, w x * H' x) = _ at hIbH
  rw [hIbK, hIbH]
  have hb := mul_le_mul_of_nonneg_left (hle b ⟨hab, le_rfl⟩) hwb
  linarith only [hint, hb]

end Chord
