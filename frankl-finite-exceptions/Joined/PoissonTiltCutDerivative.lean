module

public import Joined.PoissonTiltCutWeight

@[expose] public section

/-! The derivative identity for the stationary tilted cutoff. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

set_option maxHeartbeats 1000000 in
theorem poisson_tiltedTailMass_stationary_deriv (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (b L s : ℝ) (hL : 0 ≤ L)
    (hG : κ {0} ≠ 0 → HasDerivAt (cdf (P : Measure ℝ)) L b)
    (hJ : ∀ᵐ w ∂κ, cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    HasDerivAt (tiltedTailMass (P : Measure ℝ) b)
      (-(∫ w, poissonTiltCutWeight κ P hP b L s w ∂κ)) s := by
  let K := poissonSpectralTilt κ s
  let Q := poissonCenteredTilt κ P hP s
  let c := b-poissonTiltMean κ s
  let F := poissonGainRatio Q c
  let f := Real.exp (s*b-poissonExponent κ s)*L
  let W := poissonTiltCutWeight κ P hP b L s
  let χ := ({0} : Set ℝ).indicator (fun _ => f)
  letI : IsFiniteMeasure K := poisson_spectralTilt_finite κ s hκ
  have hK := poisson_spectralTilt_support κ s hκ
  have hQ : IsJumpLaw K Q := poisson_centeredTilt_law κ hκ P hP s
  have hK₀ : K {0} = κ {0} := poisson_spectralTilt_atom κ s
  have hQC : K {0} ≠ 0 → HasDerivAt (cdf (Q : Measure ℝ)) f c := by
    intro h
    rw [hK₀] at h
    exact poisson_centeredTilt_cdf_hasDerivAt κ P hP s b L (hG h)
  have hW : Integrable W κ := poisson_tiltCutWeight_integrable κ hκ P hP b L s hL hJ
  have hχ : Integrable χ κ := (integrable_const f).indicator (measurableSet_singleton _)
  have hD (w : ℝ) : W w = χ w-Real.exp (s*w)*F w := by
    by_cases hw : w = 0
    · subst w
      simp [W,χ,f,F,poissonGainRatio,poissonTiltCutWeight]
    · simp [W,χ,F,Q,c,poissonTiltCutWeight,hw]
  have hFκ : Integrable (fun w => Real.exp (s*w)*F w) κ := by
    convert hχ.sub hW using 1
    funext w
    change _ = χ w-W w
    rw [hD]
    ring
  have hfM : Measurable (fun w : ℝ => ENNReal.ofReal (Real.exp (s*w))) := by fun_prop
  have hFF : Integrable F K := by
    unfold K poissonSpectralTilt
    apply (integrable_withDensity_iff_integrable_smul' hfM
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul] using hFκ
  have hI : (∫ w, F w ∂K) = ∫ w, Real.exp (s*w)*F w ∂κ := by
    unfold K poissonSpectralTilt
    rw [integral_withDensity_eq_integral_toReal_smul hfM
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul]
  have hχI : (∫ w, χ w ∂κ) = f*κ.real {0} := by
    rw [show χ = ({0} : Set ℝ).indicator (fun _ => f) from rfl,
      integral_indicator (measurableSet_singleton _),setIntegral_const,smul_eq_mul,mul_comm]
  have hMom := poisson_cut_stein K hK Q hQ c f hQC hFF
  have hDer := poisson_tiltedTailMass_cutMoment κ hκ P hP b s
  change HasDerivAt (tiltedTailMass (P : Measure ℝ) b) (poissonCutMoment Q c) s at hDer
  refine hDer.congr_deriv ?_
  rw [hMom,hI,show K.real {0} = κ.real {0} from congrArg ENNReal.toReal hK₀,
    show (∫ w, W w ∂κ) = ∫ w, χ w-Real.exp (s*w)*F w ∂κ from
      integral_congr_ae (ae_of_all _ hD),integral_sub hχ hFκ,hχI]
  ring

end Diffuse
