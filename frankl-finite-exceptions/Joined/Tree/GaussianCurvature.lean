module

public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory

namespace WindowTree

/-- Gaussian averaging in §24.6(2), parameterized by variance. -/
noncomputable def gaussianCurvatureAverage (v : ℝ≥0) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f (t*x+y) ∂gaussianReal 0 ((1-t^2).toNNReal * v)

/-- Composing a Gaussian affine average with a second Gaussian integral
adds the variances after scaling the first input. -/
theorem gaussian_affine_integral (m c : ℝ) (u v : ℝ≥0) (f : ℝ → ℝ)
    (hf : Measurable f)
    (hi : Integrable f (gaussianReal (c*m) ((c^2).toNNReal * u + v))) :
    (∫ x, ∫ y, f (c*x+y) ∂gaussianReal 0 v ∂gaussianReal m u) =
      (∫ x, f x ∂gaussianReal (c*m) ((c^2).toNNReal * u + v)) := by
  let g : ℝ → ℝ := fun x => ∫ y, f (x+y) ∂gaussianReal 0 v
  have hg : StronglyMeasurable g := by
    exact (hf.comp (show Measurable (fun xy : ℝ × ℝ => xy.1 + xy.2) by fun_prop)).stronglyMeasurable
      |>.integral_prod_right'
  change (∫ x, g (c*x) ∂gaussianReal m u) = _
  rw [← integral_map (show AEMeasurable (c * ·) (gaussianReal m u) by fun_prop) hg.aestronglyMeasurable,
    gaussianReal_map_const_mul]
  have hc : (gaussianReal (c*m) ((c^2).toNNReal * u)) ∗ (gaussianReal 0 v) =
      gaussianReal (c*m) ((c^2).toNNReal * u + v) := by rw [gaussianReal_conv_gaussianReal, add_zero]
  rw [← hc] at hi ⊢
  have he : NNReal.mk (c^2) (sq_nonneg c) = (c^2).toNNReal :=
    NNReal.eq (by
      change c^2 = ((c^2).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (sq_nonneg _)])
  rw [he]
  exact (integral_conv hi).symm

/-- The Gaussian average has the same centred Gaussian mean as its
input, including when the variance is zero. -/
theorem gaussianCurvatureAverage_mean (v : ℝ≥0) (t : ℝ) (ht : |t| ≤ 1)
    (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable f (gaussianReal 0 v)) :
    (∫ x, gaussianCurvatureAverage v t f x ∂gaussianReal 0 v) =
      ∫ x, f x ∂gaussianReal 0 v := by
  have hq : 0 ≤ 1-t^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at h
    linarith
  have hv : (t^2).toNNReal * v + (1-t^2).toNNReal * v = v := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hq, Real.coe_toNNReal _ (sq_nonneg t)]
    ring
  have h := gaussian_affine_integral 0 t v ((1-t^2).toNNReal * v) f hf
  rw [mul_zero, hv] at h
  exact h hi

/-- Shifting the Gaussian mean converts the kernel to a single
Gaussian integral. -/
theorem gaussianCurvatureAverage_as_integral (v : ℝ≥0) (t : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (x : ℝ) :
    gaussianCurvatureAverage v t f x =
      ∫ y, f y ∂gaussianReal (t*x) ((1-t^2).toNNReal * v) := by
  let V := (1-t^2).toNNReal * v
  have h := integral_map (μ := gaussianReal 0 V)
    (f := f) (show AEMeasurable (t*x + ·) (gaussianReal 0 V) by fun_prop)
    hf.aestronglyMeasurable
  rw [gaussianReal_map_const_add, zero_add] at h
  exact h.symm

/-- The Gaussian part of the conditional aggregate calculation in
§24.6(2). The aggregate smoothing has variance v(1+a)/2, and
conditioning on the first score gives the parameter (1-a)/2. -/
theorem gaussianCurvatureAggregate (v : ℝ≥0) (a x : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable f (gaussianReal (((1-a)/2)*x) ((1-((1-a)/2)^2).toNNReal*v))) :
    (∫ z, 2 * (∫ y, f (z/2+y) ∂gaussianReal 0 (((1+a)/2).toNNReal*v))
      ∂gaussianReal ((1-a)*x) ((1-a^2).toNNReal*v)) =
    2 * gaussianCurvatureAverage v ((1-a)/2) f x := by
  let b : ℝ := (1-a)/2
  have h1 : 0 ≤ 1-a^2 := by nlinarith [mul_le_mul_of_nonneg_right ha' ha]
  have h2 : 0 ≤ (1+a)/2 := by linarith
  have h3 : 0 ≤ 1-b^2 := by
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hb' : b ≤ 1 := by dsimp [b]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hb' hb]
  have h4 : (((1/2 : ℝ)^2).toNNReal * ((1-a^2).toNNReal*v)) +
      ((1+a)/2).toNNReal*v = (1-b^2).toNNReal*v := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2,
      Real.coe_toNNReal _ h3, Real.coe_toNNReal _ (sq_nonneg (1/2 : ℝ))]
    dsimp [b]
    ring
  have hm : (1/2 : ℝ)*((1-a)*x) = b*x := by dsimp [b]; ring
  have h := gaussian_affine_integral ((1-a)*x) (1/2) ((1-a^2).toNNReal * v)
    (((1+a)/2).toNNReal * v) f hf
  rw [hm, h4] at h
  rw [integral_const_mul, gaussianCurvatureAverage_as_integral v b f hf x]
  congr 1
  simpa [div_eq_inv_mul] using h hi

/-- Gaussian smoothing commutes with reflection. -/
theorem gaussianCurvatureAverage_reflect (v : ℝ≥0) (t : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) :
    gaussianCurvatureAverage v t (fun z => f (-z)) x = gaussianCurvatureAverage v t f (-x) := by
  let V := (1-t^2).toNNReal*v
  have h := integral_map (μ := gaussianReal 0 V) (f := fun y => f (t*(-x)+y))
    (show AEMeasurable (fun y : ℝ => -y) (gaussianReal 0 V) by fun_prop)
    (hf.comp (by fun_prop)).aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at h
  unfold gaussianCurvatureAverage
  simp only [mul_neg, neg_add] at h ⊢
  exact h.symm

/-- Smoothing also preserves integrability in the centred Gaussian law. -/
theorem gaussianCurvatureAverage_integrable (v : ℝ≥0) (t : ℝ) (ht : |t| ≤ 1)
    (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable f (gaussianReal 0 v)) :
    Integrable (gaussianCurvatureAverage v t f) (gaussianReal 0 v) := by
  let V := (1-t^2).toNNReal*v
  let U := (t^2).toNNReal*v
  have hq : 0 ≤ 1-t^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at h
    linarith
  have hsum : U + V = v := by
    apply NNReal.eq
    simp only [U,V,NNReal.coe_add,NNReal.coe_mul,Real.coe_toNNReal _ hq,Real.coe_toNNReal _ (sq_nonneg t)]
    ring
  have hconv : (gaussianReal 0 U) ∗ (gaussianReal 0 V) = gaussianReal 0 v := by
    rw [gaussianReal_conv_gaussianReal, zero_add, hsum]
  have hProd : Integrable (fun z : ℝ × ℝ => f (z.1+z.2))
      ((gaussianReal 0 U).prod (gaussianReal 0 V)) := by
    have h : Integrable f ((gaussianReal 0 U) ∗ (gaussianReal 0 V)) := hconv ▸ hi
    rw [Measure.conv] at h
    exact (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp h
  let g (x : ℝ) := ∫ y, f (x+y) ∂gaussianReal 0 V
  have hg : StronglyMeasurable g := (hf.comp (show Measurable
    (fun z : ℝ × ℝ => z.1+z.2) by fun_prop)).stronglyMeasurable.integral_prod_right'
  have hmap : (gaussianReal 0 v).map (t*·) = gaussianReal 0 U := by
    rw [gaussianReal_map_const_mul, mul_zero]
    exact congrArg (gaussianReal 0) (congrArg (· * v) (NNReal.eq (by
      change t^2 = ((t^2).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (sq_nonneg t)])))
  have hgi : Integrable g ((gaussianReal 0 v).map (t*·)) := by
    rw [hmap]
    exact hProd.integral_prod_left
  exact (integrable_map_measure hg.aestronglyMeasurable (by fun_prop)).mp hgi

end WindowTree
