module

public import Joined.PoissonCenteredSpectralTilt
public import Joined.PoissonGainRatio

@[expose] public section

/-! Tilted masses of the closed-cut jump intervals. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

def poissonJumpInterval (b w : ℝ) : Set ℝ :=
  Ioc (min b (b-w)) (max b (b-w))

theorem poisson_cdf_interval (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    μ.real (Ioc a b) = cdf μ b-cdf μ a := by
  have he : Ioc a b = Iic b \ Iic a := by
    ext x
    simp only [mem_Ioc,Set.mem_sdiff,mem_Iic,not_le,and_comm]
  rw [he,measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic,
    cdf_eq_real,cdf_eq_real]

theorem poisson_gainRatio_interval (P : ProbabilityMeasure ℝ) (b w : ℝ) :
    -poissonGainRatio P b w = (P : Measure ℝ).real (poissonJumpInterval b w)/|w| := by
  by_cases hw : 0 ≤ w
  · have h : b-w ≤ b := sub_le_self _ hw
    rw [poissonJumpInterval,min_eq_right h,max_eq_left h,poisson_cdf_interval _ h,
      cdf_eq_real,cdf_eq_real,poissonGainRatio,abs_of_nonneg hw,← neg_div]
    ring
  · have hw' : w ≤ 0 := (lt_of_not_ge hw).le
    have h : b ≤ b-w := by linarith only [hw']
    rw [poissonJumpInterval,min_eq_left h,max_eq_right h,poisson_cdf_interval _ h,
      cdf_eq_real,cdf_eq_real,poissonGainRatio,abs_of_nonpos hw',div_neg]

theorem poisson_stationary_interval (P : ProbabilityMeasure ℝ) (b L w : ℝ)
    (h : cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    (P : Measure ℝ).real (poissonJumpInterval b w) = L*|w| := by
  by_cases hw : 0 ≤ w
  · have hh : b-w ≤ b := sub_le_self _ hw
    rw [poissonJumpInterval,min_eq_right hh,max_eq_left hh,poisson_cdf_interval _ hh,
      h,abs_of_nonneg hw]
  · have hw' : w ≤ 0 := (lt_of_not_ge hw).le
    have hh : b ≤ b-w := by linarith only [hw']
    rw [poissonJumpInterval,min_eq_left hh,max_eq_right hh,poisson_cdf_interval _ hh,
      abs_of_nonpos hw']
    linarith only [h, mul_neg L w]

theorem poisson_tilt_real_apply (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (s : ℝ) (A : Set ℝ) :
    (μ.tilted (fun z => s*id z)).real A = ∫ z in A, Real.exp (s*z-poissonExponent κ s) ∂μ := by
  have hm : mgf id μ s = Real.exp (poissonExponent κ s) := (hμ s).2
  rw [measureReal_def,tilted_mul_apply_eq_ofReal_integral_mgf (X := id),hm]
  simp_rw [id_eq,← Real.exp_sub]
  exact ENNReal.toReal_ofReal (integral_nonneg fun z => Real.exp_nonneg _)

theorem poisson_tilt_interval_mass_translate (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (s m b w : ℝ) :
    ((μ.tilted (fun z => s*id z)).map (fun z => z-m)).real (poissonJumpInterval (b-m) w) =
      ∫ z in poissonJumpInterval b w, Real.exp (s*z-poissonExponent κ s) ∂μ := by
  have he : (fun z : ℝ => z-m) ⁻¹' poissonJumpInterval (b-m) w = poissonJumpInterval b w := by
    ext z
    by_cases hw : 0 ≤ w
    · have h₁ : b-m-w ≤ b-m := sub_le_self _ hw
      have h₂ : b-w ≤ b := sub_le_self _ hw
      simp only [poissonJumpInterval,mem_preimage,min_eq_right h₁,max_eq_left h₁,
        min_eq_right h₂,max_eq_left h₂,mem_Ioc]
      rw [show b-m-w = b-w-m by ring,sub_lt_sub_iff_right,sub_le_sub_iff_right]
    · have hw' : w ≤ 0 := (lt_of_not_ge hw).le
      have h₁ : b-m ≤ b-m-w := by linarith only [hw']
      have h₂ : b ≤ b-w := by linarith only [hw']
      simp only [poissonJumpInterval,mem_preimage,min_eq_left h₁,max_eq_right h₁,
        min_eq_left h₂,max_eq_right h₂,mem_Ioc]
      rw [show b-m-w = b-w-m by ring,sub_lt_sub_iff_right,sub_le_sub_iff_right]
  rw [measureReal_def,Measure.map_apply (by fun_prop)
    (show MeasurableSet (poissonJumpInterval (b-m) w) from measurableSet_Ioc),he,← measureReal_def,
    poisson_tilt_real_apply κ μ hμ]

theorem poisson_tilt_interval_ub (κ : Measure ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : IsJumpLaw κ μ) (b s w M : ℝ)
    (hM : ∀ z ∈ poissonJumpInterval b w, Real.exp (s*(z-b+w)) ≤ M) :
    Real.exp (s*w)*(∫ z in poissonJumpInterval b w, Real.exp (s*z-poissonExponent κ s) ∂(μ : Measure ℝ)) ≤
      (μ : Measure ℝ).real (poissonJumpInterval b w) * (Real.exp (s*b-poissonExponent κ s)*M) := by
  have hI := ((hμ s).1.div_const (Real.exp (poissonExponent κ s))).const_mul (Real.exp (s*w))
  simp_rw [← Real.exp_sub] at hI
  rw [← integral_const_mul]
  have hh := setIntegral_mono_on hI.integrableOn
    (integrableOn_const (C := Real.exp (s*b-poissonExponent κ s)*M) (measure_ne_top _ _))
    (show MeasurableSet (poissonJumpInterval b w) from measurableSet_Ioc) (fun z hz => by
      rw [← Real.exp_add,show s*w+(s*z-poissonExponent κ s) =
          (s*b-poissonExponent κ s)+s*(z-b+w) by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (hM z hz) (Real.exp_nonneg _))
  simpa only [setIntegral_const,smul_eq_mul] using hh

theorem poisson_tilt_interval_lb (κ : Measure ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : IsJumpLaw κ μ) (b s w M : ℝ)
    (hM : ∀ z ∈ poissonJumpInterval b w, M ≤ Real.exp (s*(z-b+w))) :
    (μ : Measure ℝ).real (poissonJumpInterval b w) * (Real.exp (s*b-poissonExponent κ s)*M) ≤
      Real.exp (s*w)*(∫ z in poissonJumpInterval b w, Real.exp (s*z-poissonExponent κ s) ∂(μ : Measure ℝ)) := by
  have hI := ((hμ s).1.div_const (Real.exp (poissonExponent κ s))).const_mul (Real.exp (s*w))
  simp_rw [← Real.exp_sub] at hI
  rw [← integral_const_mul]
  have hh := setIntegral_mono_on (integrableOn_const (C := Real.exp (s*b-poissonExponent κ s)*M) (measure_ne_top _ _)) hI.integrableOn
    (show MeasurableSet (poissonJumpInterval b w) from measurableSet_Ioc) (fun z hz => by
      rw [← Real.exp_add,show s*w+(s*z-poissonExponent κ s) =
          (s*b-poissonExponent κ s)+s*(z-b+w) by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (hM z hz) (Real.exp_nonneg _))
  simpa only [setIntegral_const,smul_eq_mul] using hh

end Diffuse
