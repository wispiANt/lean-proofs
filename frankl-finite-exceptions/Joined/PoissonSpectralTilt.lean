module

public import Joined.ExponentEnvelope

@[expose] public section

/-! Exponential tilting of the squared-jump measure. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

def poissonSpectralTilt (κ : Measure ℝ) (s : ℝ) : Measure ℝ :=
  κ.withDensity (fun w => ENNReal.ofReal (Real.exp (s*w)))

def poissonMeanKernel (s w : ℝ) : ℝ := s*∫ y in (0:ℝ)..1, Real.exp (s*y*w)

private def poissonScaledKernel (s w : ℝ) : ℝ :=
  s^2*(∫ y in (0:ℝ)..1, (1-y)*Real.exp (s*y*w))

theorem poisson_spectralTilt_support (κ : Measure ℝ) (s : ℝ)
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) : poissonSpectralTilt κ s (Icc (-1:ℝ) 1)ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ hκ

theorem poisson_spectralTilt_finite (κ : Measure ℝ) [IsFiniteMeasure κ] (s : ℝ)
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) : IsFiniteMeasure (poissonSpectralTilt κ s) := by
  constructor
  rw [poissonSpectralTilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.exp |s|)) ?_).trans_lt ?_
  · filter_upwards [mem_ae_iff.mpr hκ] with w hw
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg s) (abs_le.mpr hw))))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem poisson_meanKernel_integrable (κ : Measure ℝ) [IsFiniteMeasure κ] (s : ℝ)
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) : Integrable (poissonMeanKernel s) κ := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (s*p.2*p.1)) :=
    (show Continuous _ by fun_prop).stronglyMeasurable
  have hk : StronglyMeasurable (fun w : ℝ => ∫ y in (0:ℝ)..1, Real.exp (s*y*w)) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hm.integral_prod_right' (ν := volume.restrict (Ioc 0 1))
  apply (integrable_const (|s| * Real.exp |s|)).mono' (hk.const_mul _).aestronglyMeasurable
  filter_upwards [mem_ae_iff.mpr hκ] with w hw
  have hi : IntervalIntegrable (fun y : ℝ => Real.exp (s*y*w)) volume 0 1 :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (s*y*w))).intervalIntegrable _ _
  have h0 := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (f := fun y : ℝ => Real.exp (s*y*w)) (fun y _ => Real.exp_nonneg _)
  change ‖s*(∫ y in (0:ℝ)..1, Real.exp (s*y*w))‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h0]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi
    (intervalIntegrable_const (c := Real.exp |s|)) (fun y hy => Real.exp_le_exp.mpr
      ((le_abs_self _).trans (by
        rw [abs_mul,abs_mul,abs_of_nonneg hy.1]
        exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg s) hy.1) (abs_le.mpr hw)).trans
          (mul_le_of_le_one_right (abs_nonneg s) hy.2))))
  simpa using h

private theorem poisson_scaledKernel_mul_sq (s w : ℝ) :
    w^2*poissonScaledKernel s w = Real.exp (s*w)-1-s*w := by
  rw [poissonScaledKernel,← mul_assoc,← mul_pow,mul_comm w s]
  simpa only [mul_right_comm s] using exp_remainder_integral (s*w)

theorem poisson_meanKernel_mul (s w : ℝ) :
    w*poissonMeanKernel s w = Real.exp (s*w)-1 := by
  have h (y : ℝ) : HasDerivAt (fun y => Real.exp (s*y*w))
      ((w*s)*Real.exp (s*y*w)) y := by
    have h₁ : HasDerivAt (fun y => s*y*w) (s*w) y := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul s).mul_const w
    exact h₁.exp.congr_deriv (by ring)
  have hi : IntervalIntegrable (fun y : ℝ => (w*s)*Real.exp (s*y*w)) volume 0 1 :=
    (by fun_prop : Continuous (fun y : ℝ => (w*s)*Real.exp (s*y*w))).intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => h y) hi
  rw [intervalIntegral.integral_const_mul] at hh
  simpa only [poissonMeanKernel,← mul_assoc,mul_one,mul_zero,zero_mul,Real.exp_zero] using hh

private theorem poisson_kernel_shift (s t w : ℝ) :
    poissonScaledKernel (s+t) w-poissonScaledKernel s w-t*poissonMeanKernel s w =
      Real.exp (s*w)*poissonScaledKernel t w := by
  by_cases h₀ : w = 0
  · subst w
    have hI : (∫ y : ℝ in 0..1, 1-y) = 1/2 := by
      change (∫ y : ℝ in 0..1, (fun _ : ℝ => 1) y-id y) = _
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const]
      change (1-0)*1-(∫ y : ℝ in 0..1, y) = _
      rw [integral_id]
      norm_num
    simp only [poissonScaledKernel,poissonMeanKernel,mul_zero,Real.exp_zero,mul_one,
      intervalIntegral.integral_const,sub_zero,hI,one_smul,one_mul]
    ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
    have hD := poisson_meanKernel_mul s w
    simp only [mul_sub,poisson_scaledKernel_mul_sq,
      show w^2*(t*poissonMeanKernel s w) = w*t*(w*poissonMeanKernel s w) by ring,
      hD,show w^2*(Real.exp (s*w)*poissonScaledKernel t w) =
        Real.exp (s*w)*(w^2*poissonScaledKernel t w) by ring,poisson_scaledKernel_mul_sq,
      add_mul,Real.exp_add (s*w) (t*w)]
    ring

theorem poisson_exponent_spectralTilt (κ : Measure ℝ) [IsFiniteMeasure κ] (s t : ℝ)
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) :
    poissonExponent κ (s+t)-poissonExponent κ s-t*(∫ w, poissonMeanKernel s w ∂κ) =
      poissonExponent (poissonSpectralTilt κ s) t := by
  have hI (x : ℝ) : Integrable (poissonScaledKernel x) κ :=
    (poisson_jumpKernel_integrable κ x hκ).const_mul _
  let K := poissonSpectralTilt κ s
  letI : IsFiniteMeasure K := poisson_spectralTilt_finite κ s hκ
  have hK := (poisson_jumpKernel_integrable K t (poisson_spectralTilt_support κ s hκ)).const_mul (t^2)
  have hEq (μ : Measure ℝ) (x : ℝ) : poissonExponent μ x = ∫ w, poissonScaledKernel x w ∂μ := by
    simp_rw [poissonExponent,poissonScaledKernel,integral_const_mul]
  rw [hEq κ (s+t),hEq κ s,hEq K t,← integral_sub (hI (s+t)) (hI s),← integral_const_mul]
  let f (w : ℝ) := poissonScaledKernel (s+t) w-poissonScaledKernel s w
  let g (w : ℝ) := t*poissonMeanKernel s w
  have hh := integral_sub (f := f) (g := g)
    ((hI (s+t)).sub (hI s)) ((poisson_meanKernel_integrable κ s hκ).const_mul t)
  change (∫ w, f w ∂κ)-(∫ w, g w ∂κ) = _
  rw [← hh]
  change (∫ w, poissonScaledKernel (s+t) w-poissonScaledKernel s w-t*poissonMeanKernel s w ∂κ) =
    ∫ w, poissonScaledKernel t w ∂K
  rw [show K = κ.withDensity (fun w => ENNReal.ofReal (Real.exp (s*w))) from rfl,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    change poissonScaledKernel (s+t) w-poissonScaledKernel s w-t*poissonMeanKernel s w =
      (ENNReal.ofReal (Real.exp (s*w))).toReal • poissonScaledKernel t w
    rw [poisson_kernel_shift,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul]

end Diffuse
