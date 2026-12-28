module

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Joined.LastTools.GaussInt

@[expose] public section

open MeasureTheory ProbabilityTheory LastTools
open scoped NNReal

namespace WindowCompare

/-- A Gaussian with variance (v) is the image of the standard Gaussian under scaling. -/
theorem gaussian_from_standard (v : ℝ≥0) :
    gau.map (fun z => Real.sqrt v * z) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)

theorem gaussian_integral_scaled (v : ℝ≥0) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂gaussianReal 0 v) = ∫ z, f (Real.sqrt v * z) ∂gau := by
  rw [← gaussian_from_standard, integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem integrable_gaussian_quadratic (v : ℝ≥0) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + |x|)^2) (t : ℝ) :
    Integrable (fun x => f (t + x)) (gaussianReal 0 v) := by
  have hc : Continuous (fun x => f (t + x)) := by fun_prop
  rw [← gaussian_from_standard,
    integrable_map_measure hc.aestronglyMeasurable (by fun_prop)]
  exact integrable_growth (by fun_prop) (growth_affine hC hb t (Real.sqrt v))

theorem gaussian_integrable_add (v w : ℝ≥0) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + |x|)^2) :
    Integrable (fun xy : ℝ × ℝ => f (xy.1 + xy.2)) ((gaussianReal 0 v).prod (gaussianReal 0 w)) := by
  have h := integrable_gaussian_quadratic (v + w) hf hC hb 0
  simp only [zero_add] at h
  rw [← show gaussianReal 0 v ∗ gaussianReal 0 w = gaussianReal 0 (v + w) by
    simpa only [zero_add] using
      (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := w))] at h
  exact (integrable_map_measure h.aestronglyMeasurable (by fun_prop)).mp h

theorem gaussian_integral_add (v w : ℝ≥0) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * (1 + |x|)^2) :
    (∫ x, ∫ y, f (x + y) ∂gaussianReal 0 w ∂gaussianReal 0 v) =
      ∫ z, f z ∂gaussianReal 0 (v + w) := by
  rw [← integral_prod _ (gaussian_integrable_add v w hf hC hb)]

  have hc := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := w)
  rw [zero_add] at hc
  rw [← hc]
  unfold Measure.conv
  exact (integral_map (by fun_prop) hf.aestronglyMeasurable).symm

end WindowCompare
