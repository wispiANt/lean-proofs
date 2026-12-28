module

public import Joined.PoissonGeneralStein
public import Joined.PoissonTiltDensity
public import Joined.PoissonTiltMass

@[expose] public section

/-! Translating the tilted mean to zero and preserving the closed cutoff. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

def poissonCenteredTilt (κ : Measure ℝ) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (s : ℝ) : ProbabilityMeasure ℝ :=
  letI : IsProbabilityMeasure ((P : Measure ℝ).tilted (fun z => s*id z)) :=
    isProbabilityMeasure_tilted (hP s).1
  ⟨((P : Measure ℝ).tilted (fun z => s*id z)).map (fun z => z-poissonTiltMean κ s),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

theorem poisson_centeredTilt_law (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (s : ℝ) : IsJumpLaw (poissonSpectralTilt κ s) (poissonCenteredTilt κ P hP s) :=
  poisson_centered_spectralTilt κ P hκ hP s

theorem poisson_spectralTilt_atom (κ : Measure ℝ) (s : ℝ) :
    poissonSpectralTilt κ s {0} = κ {0} := by
  rw [poissonSpectralTilt,withDensity_apply _ (measurableSet_singleton _),Measure.restrict_singleton,
    lintegral_smul_measure,lintegral_dirac (0:ℝ) (fun w => ENNReal.ofReal (Real.exp (s*w)))]
  simp

set_option maxHeartbeats 700000 in
theorem poisson_centeredTilt_cdf_hasDerivAt (κ : Measure ℝ) (P : ProbabilityMeasure ℝ)
    (hP : IsJumpLaw κ P) (s b f : ℝ) (hf : HasDerivAt (cdf (P : Measure ℝ)) f b) :
    HasDerivAt (cdf (poissonCenteredTilt κ P hP s : Measure ℝ))
      (Real.exp (s*b-poissonExponent κ s)*f) (b-poissonTiltMean κ s) := by
  let T := ((P : Measure ℝ).tilted (fun z => s*id z))
  let m := poissonTiltMean κ s
  let Q := poissonCenteredTilt κ P hP s
  letI : IsProbabilityMeasure T := isProbabilityMeasure_tilted (hP s).1
  have he (x : ℝ) : cdf (Q : Measure ℝ) x = cdf T (x+m) := by
    rw [cdf_eq_real,cdf_eq_real]
    change (T.map (fun z => z-m)).real (Iic x) = T.real (Iic (x+m))
    have hp : (fun z : ℝ => z-m) ⁻¹' Iic x = Iic (x+m) := by
      ext z
      change z-m ≤ x ↔ z ≤ x+m
      exact sub_le_iff_le_add
    rw [measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic,hp]
    rfl
  have h := poisson_tilt_cdf_hasDerivAt κ (P : Measure ℝ) hP s b f hf
  have h' := (hasDerivAt_id (b-m)).add_const m
  have haa : b-m+m = b := sub_add_cancel b m
  change HasDerivAt (cdf T) (Real.exp (s*b-poissonExponent κ s)*f) b at h
  have hh : HasDerivAt (cdf T) (Real.exp (s*b-poissonExponent κ s)*f) (b-m+m) :=
    by simpa only [haa] using h
  have hh' := hh.comp (b-m) h'
  have he' : (fun x => cdf T (x+m)) = (cdf (Q : Measure ℝ) : ℝ → ℝ) :=
    (funext he).symm
  change HasDerivAt (fun x => cdf T (x+m)) ((Real.exp (s*b-poissonExponent κ s)*f)*1) (b-m) at hh'
  rwa [he',mul_one] at hh' 

theorem poisson_tiltedTailMass_cutMoment (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P) (b s : ℝ) :
    HasDerivAt (tiltedTailMass (P : Measure ℝ) b)
      (poissonCutMoment (poissonCenteredTilt κ P hP s) (b-poissonTiltMean κ s)) s := by
  let p := (P : Measure ℝ)
  let T := p.tilted (fun z => s*id z)
  let m := poissonTiltMean κ s
  let Q := poissonCenteredTilt κ P hP s
  letI : IsProbabilityMeasure T := isProbabilityMeasure_tilted (hP s).1
  have h := jumpLaw_tiltedTailMass_centered_deriv κ p hP b s
  rw [poisson_spectralTilt_mean κ p hκ hP s, jumpLaw_tiltedTailMass_eq κ p hP b s] at h
  change HasDerivAt (tiltedTailMass p b) ((∫ z in Iic b, z ∂T)-T.real (Iic b)*m) s at h
  refine h.congr_deriv ?_
  have he : (fun z : ℝ => z-m) ⁻¹' Iic (b-m) = Iic b := by
    ext z
    exact sub_le_sub_iff_right m
  have hi : Integrable (fun z : ℝ => z) T := by
    have hi' := (poisson_jump_memLp_two (poissonSpectralTilt κ s) Q
      (poisson_centeredTilt_law κ hκ P hP s)).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
    change Integrable (fun z : ℝ => z) (T.map (fun z => z-m)) at hi'
    rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hi'
    convert hi'.add (integrable_const m) using 1
    funext z
    exact (sub_add_cancel z m).symm
  unfold poissonCutMoment
  change (∫ z in Iic b, z ∂T)-T.real (Iic b)*m =
    ∫ z in Iic (b-m), z ∂T.map (fun z => z-m)
  rw [setIntegral_map measurableSet_Iic (by fun_prop) (by fun_prop),he,
    integral_sub hi.integrableOn (integrable_const m).integrableOn,setIntegral_const,smul_eq_mul]

end Diffuse
