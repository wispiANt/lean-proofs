module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped Interval NNReal

namespace Window.Pairs
noncomputable section

/-- §32.4's weighted trial operates on the average of the derivative
on a segment of length (1/P) in the sum variable. -/
theorem trial_weight_average (F G : ℝ → ℝ) (hFG : ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) (P w : ℝ) (hP : P ≠ 0) :
    P * (F w - F (w - 1/P)) = ∫ s in 0..1, G (w - s/P) := by
  let f (s : ℝ) := F (w - s/P)
  let g (s : ℝ) := (-1/P) * G (w - s/P)
  have h (s : ℝ) : HasDerivAt f (g s) s := by
    have hi : HasDerivAt (fun s : ℝ => w - s/P) (-(1/P)) s := by
      simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id s).const_mul P⁻¹).const_sub w
    have h := (hFG (w - s/P)).comp s hi
    simpa [f, g, Function.comp_def, mul_comm, div_eq_mul_inv] using h
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => h s) (hgc.intervalIntegrable _ _)
  change (∫ s in 0..1, (-1/P) * G (w - s/P)) = F (w - 1/P) - F (w - 0/P) at H
  rw [intervalIntegral.integral_const_mul, zero_div, sub_zero] at H
  have HH := congrArg (fun x : ℝ => (-P) * x) H
  rw [← mul_assoc, show (-P) * (-1/P) = 1 by field_simp, one_mul] at HH
  linarith only [show (∫ s in 0..1, G (w - s/P)) = P * (F w - F (w - 1/P)) by
    convert HH using 1; ring]

/-- The additional factor (1/P) in the pointwise estimate for the
difference of consecutive trial weights. -/
theorem trial_consecutive_weight_error (F G : ℝ → ℝ)
    (hFG : ∀ x, HasDerivAt F (G x) x) (K : ℝ≥0) (hG : LipschitzWith K G)
    (P w : ℝ) (hP : 0 < P) :
    |P * (F w - F (w - 1/P)) - P * (F (w - 1/P) - F (w - 1/P - 1/P))| ≤
      (K : ℝ) / P := by
  rw [trial_weight_average F G hFG hG.continuous P w hP.ne',
    trial_weight_average F G hFG hG.continuous P (w - 1/P) hP.ne']
  have h₁ : Continuous (fun s : ℝ => G (w - s/P)) := by
    have := hG.continuous
    fun_prop
  have h₂ : Continuous (fun s : ℝ => G (w - 1/P - s/P)) := by
    have := hG.continuous
    fun_prop
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (K : ℝ) / P) ?_).trans_eq
    (by simp)
  intro s _
  have h := hG.dist_le_mul (w - s/P) (w - 1/P - s/P)
  rw [Real.dist_eq, Real.dist_eq, show w - s/P - (w - 1/P - s/P) = 1/P by ring,
    abs_of_pos (one_div_pos.mpr hP), mul_one_div] at h
  simpa only [Real.norm_eq_abs] using h

/-- The Gaussian comparison of §32.6(2) is centered at unit mass:
when the sum score is fixed the two expected primitives differ by
the grid step. -/
theorem trial_gaussian_unit_mass (μ : Measure ℝ) (F : ℝ → ℝ → ℝ)
    (P w : ℝ) (hP : P ≠ 0)
    (hF : ∀ u, Integrable (fun t => F t u) μ)
    (hm : ∀ u, (∫ t, F t u ∂μ) = u) :
    (∫ t, P * (F t w - F t (w - 1/P)) ∂μ) = 1 := by
  rw [integral_const_mul, integral_sub (hF w) (hF (w - 1/P)), hm, hm]
  field_simp
  ring


end
end Window.Pairs
