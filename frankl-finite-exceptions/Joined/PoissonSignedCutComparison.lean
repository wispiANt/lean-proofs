module

public import Joined.PoissonTiltCutDerivative

@[expose] public section

/-! The positive and negative pointwise estimates in Step 4. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

theorem poisson_positive_weight_compare (κ : Measure ℝ) (P : ProbabilityMeasure ℝ)
    (hP : IsJumpLaw κ P) (b L y w : ℝ) (hL : 0 ≤ L) (hy : 0 ≤ y) (hw : |w| ≤ 1)
    (hJ : cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    (1-Real.exp (-y))*poissonTiltCutWeight κ P hP b L y w ≤
      (L*Real.exp (y*b-poissonExponent κ y))*poissonMeanKernel y w := by
  let A := Real.exp (y*b-poissonExponent κ y)
  have hA : 0 ≤ A := Real.exp_nonneg _
  have hq : 0 ≤ 1-Real.exp (-y) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))
  have h : (1-Real.exp (-y))*Real.exp (y*max 0 w) ≤ poissonMeanKernel y w := by
    by_cases hz : w = 0
    · subst w
      simpa [poissonMeanKernel] using (gaussian_tilt_bounds y).1
    · apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero hz)).mp
      have ht := positive_tilt_jump_bound y w (max 0 w) hy hw le_rfl
      rw [← poisson_meanKernel_mul y w] at ht
      convert ht using 1 <;> ring
  by_cases hz : w = 0
  · subst w
    rw [poissonTiltCutWeight,if_pos rfl]
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hL hA)
    simp only [max_self,mul_zero,Real.exp_zero,mul_one] at h'
    convert h' using 1 <;> unfold A <;> ring
  · have h' := poisson_tiltCutWeight_nonzero_upper κ P hP b L y w _ hz hJ (fun z hZ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (poisson_displacement_bounds hZ).2.1 hy))
    have hab := mul_le_mul_of_nonneg_left h' hq
    have hbc := mul_le_mul_of_nonneg_left h (mul_nonneg hL hA)
    exact hab.trans (by convert hbc using 1 <;> unfold A <;> ring)

theorem poisson_negative_weight_compare (κ : Measure ℝ) (P : ProbabilityMeasure ℝ)
    (hP : IsJumpLaw κ P) (b L y w : ℝ) (hL : 0 ≤ L) (hy : 0 ≤ y) (hw : |w| ≤ 1)
    (hJ : cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    (L*Real.exp ((-y)*b-poissonExponent κ (-y)))*(-poissonMeanKernel (-y) w) ≤
      (Real.exp y-1)*poissonTiltCutWeight κ P hP b L (-y) w := by
  let A := Real.exp ((-y)*b-poissonExponent κ (-y))
  have hA : 0 ≤ A := Real.exp_nonneg _
  have hq : 0 ≤ Real.exp y-1 := sub_nonneg.mpr (Real.one_le_exp hy)
  have h : -poissonMeanKernel (-y) w ≤ (Real.exp y-1)*Real.exp ((-y)*max 0 w) := by
    by_cases hz : w = 0
    · subst w
      simpa [poissonMeanKernel] using (gaussian_tilt_bounds y).2
    · apply (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero hz)).mp
      have ht := negative_tilt_jump_bound y w (max 0 w) hy hw le_rfl
      rw [show -(y*w) = (-y)*w by ring,show -(y*max 0 w) = (-y)*max 0 w by ring,
        show w*(1-Real.exp ((-y)*w)) = -(w*(Real.exp ((-y)*w)-1)) by ring,
        ← poisson_meanKernel_mul (-y) w] at ht
      convert ht using 1 <;> ring
  by_cases hz : w = 0
  · subst w
    rw [poissonTiltCutWeight,if_pos rfl]
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hL hA)
    simp only [max_self,mul_zero,Real.exp_zero,mul_one] at h'
    convert h' using 1 <;> unfold A <;> ring
  · have h' := poisson_tiltCutWeight_nonzero_lower κ P hP b L (-y) w _ hz hJ (fun z hZ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (poisson_displacement_bounds hZ).2.1 (neg_nonpos.mpr hy)))
    have hbc := mul_le_mul_of_nonneg_left h' hq
    have hab := mul_le_mul_of_nonneg_left h (mul_nonneg hL hA)
    exact hab.trans (by convert hbc using 1 <;> unfold A <;> ring)

theorem poisson_signed_weight_compare_integral (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (b L y : ℝ) (hL : 0 ≤ L) (hy : 0 ≤ y)
    (hJ : ∀ᵐ w ∂κ, cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    (1-Real.exp (-y))*(∫ w, poissonTiltCutWeight κ P hP b L y w ∂κ) ≤
      (L*Real.exp (y*b-poissonExponent κ y))*poissonTiltMean κ y ∧
    (L*Real.exp ((-y)*b-poissonExponent κ (-y)))*(-poissonTiltMean κ (-y)) ≤
      (Real.exp y-1)*(∫ w, poissonTiltCutWeight κ P hP b L (-y) w ∂κ) := by
  have hI (s : ℝ) : Integrable (poissonTiltCutWeight κ P hP b L s) κ :=
    poisson_tiltCutWeight_integrable κ hκ P hP b L s hL hJ
  have hF (s : ℝ) := poisson_meanKernel_integrable κ s hκ
  constructor
  · have h := integral_mono_ae ((hI y).const_mul (1-Real.exp (-y)))
      ((hF y).const_mul (L*Real.exp (y*b-poissonExponent κ y))) (by
        filter_upwards [mem_ae_iff.mpr hκ,hJ] with w hw hj
        exact poisson_positive_weight_compare κ P hP b L y w hL hy (abs_le.mpr hw) hj)
    simpa only [integral_const_mul,poissonTiltMean] using h
  · have h := integral_mono_ae ((hF (-y)).neg.const_mul (L*Real.exp ((-y)*b-poissonExponent κ (-y))))
      ((hI (-y)).const_mul (Real.exp y-1)) (by
        filter_upwards [mem_ae_iff.mpr hκ,hJ] with w hw hj
        exact poisson_negative_weight_compare κ P hP b L y w hL hy (abs_le.mpr hw) hj)
    simpa only [Pi.neg_apply,integral_const_mul,integral_neg,poissonTiltMean] using h

end Diffuse
