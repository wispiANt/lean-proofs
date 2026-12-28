module

public import Joined.PoissonSignedMaximum

@[expose] public section

/-! Finite positive measures parametrize linear jump directions. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

def poissonDirectionWeight (ν : Measure ℝ) : Measure ℝ :=
  ν.withDensity (fun w => ENNReal.ofReal (w^2))

def poissonDirectionMoment (ν : Measure ℝ) : ℝ := ∫ w, w ∂ν

def poissonDirectionGain (P : ProbabilityMeasure ℝ) (b : ℝ) (ν : Measure ℝ) : ℝ :=
  ∫ w, cdf (P : Measure ℝ) (b-w)-cdf (P : Measure ℝ) b ∂ν

theorem poisson_direction_weight_add (ν η : Measure ℝ) :
    poissonDirectionWeight (ν+η) = poissonDirectionWeight ν+poissonDirectionWeight η := by
  exact withDensity_add_measure ν η _

theorem poisson_direction_weight_smul (r : ℝ≥0∞) (ν : Measure ℝ) :
    poissonDirectionWeight (r • ν) = r • poissonDirectionWeight ν := by
  simp [poissonDirectionWeight,withDensity_smul_measure]

theorem poisson_direction_weight_added (r : ℝ≥0) (P : ProbabilityMeasure ℝ) :
    poissonDirectionWeight ((r:ℝ≥0∞) • (P : Measure ℝ)) = poissonAddedComponent r P := by
  unfold poissonAddedComponent poissonFiniteIntensityMeasure poissonDirectionWeight
  simp only [ENNReal.coe_zero,zero_smul,zero_add]
  rfl

theorem poisson_direction_moment_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Icc (-1:ℝ) 1)ᶜ = 0) : Integrable (fun x : ℝ => x) ν := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards [mem_ae_iff.mpr hν] with x hx
  exact abs_le.mpr hx

theorem poisson_direction_gain_integrable (P : ProbabilityMeasure ℝ) (b : ℝ) (ν : Measure ℝ)
    [IsFiniteMeasure ν] :
    Integrable (fun w => cdf (P : Measure ℝ) (b-w)-cdf (P : Measure ℝ) b) ν := by
  have hm : Measurable (fun x : ℝ => cdf (P : Measure ℝ) (b-x)) :=
    (cdf (P : Measure ℝ)).mono.measurable.comp (by fun_prop : Measurable (fun x : ℝ => b-x))
  apply (integrable_const (1:ℝ)).mono' (hm.sub measurable_const).aestronglyMeasurable
  exact ae_of_all _ fun w => by
    change |cdf (P : Measure ℝ) (b-w)-cdf (P : Measure ℝ) b| ≤ 1
    exact abs_le.mpr ⟨by linarith only [cdf_nonneg (P : Measure ℝ) (b-w),cdf_le_one (P : Measure ℝ) b],
      by linarith only [cdf_nonneg (P : Measure ℝ) b,cdf_le_one (P : Measure ℝ) (b-w)]⟩

theorem poisson_direction_moment_add (ν η : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hν : ν (Icc (-1:ℝ) 1)ᶜ = 0) (hη : η (Icc (-1:ℝ) 1)ᶜ = 0) :
    poissonDirectionMoment (ν+η) = poissonDirectionMoment ν+poissonDirectionMoment η :=
  integral_add_measure (poisson_direction_moment_integrable ν hν) (poisson_direction_moment_integrable η hη)

theorem poisson_direction_gain_add (P : ProbabilityMeasure ℝ) (b : ℝ)
    (ν η : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    poissonDirectionGain P b (ν+η) = poissonDirectionGain P b ν+poissonDirectionGain P b η :=
  integral_add_measure (poisson_direction_gain_integrable P b ν) (poisson_direction_gain_integrable P b η)

theorem poisson_direction_moment_smul (ν : Measure ℝ) (r : ℝ≥0) :
    poissonDirectionMoment ((r:ℝ≥0∞) • ν) = (r:ℝ)*poissonDirectionMoment ν := by
  unfold poissonDirectionMoment
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul]

theorem poisson_direction_gain_smul (P : ProbabilityMeasure ℝ) (b : ℝ) (ν : Measure ℝ) (r : ℝ≥0) :
    poissonDirectionGain P b ((r:ℝ≥0∞) • ν) = (r:ℝ)*poissonDirectionGain P b ν := by
  unfold poissonDirectionGain
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul]

theorem poisson_direction_normalize (ν : FiniteMeasure ℝ)
    (hν : (ν : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) :
    ∃ (r : ℝ≥0) (P : ProbabilityMeasure ℝ),
      (ν : Measure ℝ) = (r:ℝ≥0∞) • (P : Measure ℝ) ∧ (P : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 := by
  by_cases hz : ν = 0
  · refine ⟨0,⟨Measure.dirac 0,inferInstance⟩,by simp [hz],?_⟩
    change Measure.dirac (0:ℝ) (Icc (-1:ℝ) 1)ᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  refine ⟨ν.mass,ν.normalize,congrArg FiniteMeasure.toMeasure ν.self_eq_mass_smul_normalize,?_⟩
  rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hz]
  simp [hν]

theorem poisson_direction_gain_probability (P Q : ProbabilityMeasure ℝ) (b : ℝ) :
    poissonDirectionGain P b (Q : Measure ℝ) =
      (∫ w, cdf (P : Measure ℝ) (b-w) ∂(Q : Measure ℝ))-cdf (P : Measure ℝ) b := by
  have hm : Measurable (fun w : ℝ => cdf (P : Measure ℝ) (b-w)) :=
    (cdf (P : Measure ℝ)).mono.measurable.comp (by fun_prop : Measurable (fun w : ℝ => b-w))
  have hi : Integrable (fun w => cdf (P : Measure ℝ) (b-w)) (Q : Measure ℝ) := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
  unfold poissonDirectionGain
  rw [integral_sub hi (integrable_const _)]
  simp

end Diffuse
