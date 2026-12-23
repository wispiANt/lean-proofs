module

public import Harmonic.Change
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

@[expose] public section

open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

def orderField (B w : ℂ → ℂ) (z : ℂ) :=
  (1-z*conj z) * (B z - conj (w z)*deriv w z / (1-w z*conj (w z))) / 2 - conj z

theorem along {p : ℂ → ℂ} (hp : DifferentiableAt ℂ p 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ => p (t*v)) (deriv p 0 * v) 0 := by
  have h : HasDerivAt p (deriv p 0) ((↑(0:ℝ) : ℂ)*v) := by simpa using hp.hasDerivAt
  simpa [Function.comp_def] using (h.comp (↑(0:ℝ) : ℂ)
    ((hasDerivAt_id' (↑(0:ℝ) : ℂ)).mul_const v)).comp_ofReal

theorem order_deriv {B w : ℂ → ℂ} (hB : DifferentiableAt ℂ B 0)
    (hw : AnalyticAt ℂ w 0) (h0 : w 0 = 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ => orderField B w (t*v))
      (deriv B 0*v/2 - (1+(‖deriv w 0‖ : ℂ)^2/2)*conj v) 0 := by
  have a : HasDerivAt (fun t : ℝ => (t : ℂ)*v) v 0 := by
    simpa using along (p := id) differentiableAt_id v
  have b := along hw.differentiableAt v
  have d := (((a.mul a.star).const_sub 1).mul ((along hB v).sub
    ((b.star.mul (along hw.deriv.differentiableAt v)).div
      ((b.mul b.star).const_sub 1) (by simp [h0]))))
  have H := (d.div_const 2).sub a.star
  simp [h0] at H
  unfold orderField
  convert H using 1
  · funext t; simp
  rw [← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj]
  ring

theorem stationary_order {B w : ℂ → ℂ} (hB : DifferentiableAt ℂ B 0)
    (hw : AnalyticAt ℂ w 0) (h0 : w 0 = 0)
    (hmax : IsLocalMax (fun z => ‖orderField B w z‖) 0) :
    ‖B 0/2‖^2 ≤ 1 + (‖deriv B 0 - B 0^2/2‖ + ‖deriv w 0‖^2)/2 := by
  let A := B 0/2
  let S := deriv B 0 - B 0^2/2
  let m := ‖deriv w 0‖
  have he : orderField B w 0 = A := by simp [orderField, h0, A]
  have hl : IsLocalMax (fun t : ℝ => ‖orderField B w (t*conj A)‖^2) 0 := by
    have hc : Continuous (fun t : ℝ => (t : ℂ)*conj A) := by fun_prop
    have ht : Tendsto (fun t : ℝ => (t : ℂ)*conj A) (𝓝 0) (𝓝 0) :=
      by simpa [ContinuousAt] using hc.continuousAt (x := 0)
    filter_upwards [ht.eventually hmax] with t h
    simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
  have H := hl.hasDerivAt_eq_zero (order_deriv hB hw h0 (conj A)).norm_sq
  rw [ofReal_zero, zero_mul, he, Complex.inner, conj_conj] at H
  have eq : (deriv B 0 * conj A / 2 - (1+(m:ℂ)^2/2)*A)*conj A =
      ((‖A‖:ℂ)^2 - 1 - (m:ℂ)^2/2)*(‖A‖:ℂ)^2 + S*conj A^2/2 := by
    rw [← ofReal_pow ‖A‖, ← normSq_eq_norm_sq, ← mul_conj]
    unfold S A
    ring
  change 2 * ((deriv B 0 * conj A / 2 - (1+(m:ℂ)^2/2)*A)*conj A).re = 0 at H
  rw [eq] at H
  have he' : ((‖A‖:ℂ)^2 - 1 - (m:ℂ)^2/2)*(‖A‖:ℂ)^2 =
      (((‖A‖^2-1-m^2/2)*‖A‖^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he', add_re, ofReal_re] at H
  have h := (abs_le.mp (abs_re_le_norm (S*conj A^2/2))).1
  rw [norm_div, norm_mul, norm_pow, norm_conj, norm_ofNat] at h
  change ‖A‖^2 ≤ 1 + (‖S‖ + m^2)/2
  by_cases hz : A = 0
  · rw [hz, norm_zero]; nlinarith [norm_nonneg S]
  apply le_of_mul_le_mul_right _ (show 0 < ‖A‖^2 by positivity)
  linarith

theorem order_at_max {h g : ℂ → ℂ} (m : Good h g)
    (h0 : dil h g 0 = 0)
    (hmax : IsLocalMax (fun z => ‖orderField (logDeriv (deriv h)) (dil h g) z‖) 0) :
    ‖logDeriv (deriv h) 0/2‖^2 ≤ 1 + (‖TauCeti.schwarzian h 0‖ + ‖deriv (dil h g) 0‖^2)/2 := by
  have hz : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have a := (m.hh 0 hz).deriv
  have d := m.hd 0 hz
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (m.hh 0 hz) d]
  have hB : DifferentiableAt ℂ (logDeriv (deriv h)) 0 := by
    simp only [logDeriv, Pi.div_def]
    exact (a.deriv.div a d).differentiableAt
  exact stationary_order hB ((m.hg 0 hz).deriv.div a d) h0 hmax

end Harmonic
