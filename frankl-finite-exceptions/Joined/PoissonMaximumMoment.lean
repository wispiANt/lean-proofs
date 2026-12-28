module

public import Joined.PoissonStationaryStein

@[expose] public section

/-! The maximum has a positive slope and enough squared-jump mass. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

theorem poisson_maximum_cut_parameters (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (d : ℝ) (hd : 0 < d) (hmax : poissonMaximizes κ P d)
    (hp : poissonThresholdEnvelope d ≤ (P : Measure ℝ).real (Iic (-d))) :
    ∃ L, (κ {0} ≠ 0 → HasDerivAt (cdf (P : Measure ℝ)) L (-d)) ∧
      (∀ᵐ w ∂poissonLevyMeasure κ,
        cdf (P : Measure ℝ) (-d)-cdf (P : Measure ℝ) (-d-w) = L*w) ∧
      d ≤ Real.log 2 ∧ 0 < L ∧ L ≤ Real.exp (-d) ∧ d ≤ κ.real univ ∧
      0 < (P : Measure ℝ) (Ioi (-d)) := by
  obtain ⟨L,hSlope,hG,hJ⟩ := poisson_maximum_stationary_ae κ hκ P hP d hd hmax
  have hM := poisson_stationary_cut_moment κ hκ P hP (-d) L hG hJ
  have hI : Integrable (fun x : ℝ => x) (P : Measure ℝ) :=
    integrable_pow_of_integrable_exp_mul (X := id) (by norm_num : (1:ℝ) ≠ 0)
      (hP 1).1 (hP (-1)).1 1 |>.congr (ae_of_all _ fun _ => pow_one _)
  have hle := setIntegral_mono_on (hI.integrableOn (s := Iic (-d)))
    (integrableOn_const (measure_ne_top _ _)) measurableSet_Iic
    (fun _ hx => hx)
  rw [setIntegral_const,smul_eq_mul] at hle
  change poissonCutMoment P (-d) ≤ _ at hle
  have hm : d*(P : Measure ℝ).real (Iic (-d)) ≤ L*κ.real univ := by
    rw [hM] at hle
    linarith only [hle,mul_comm ((P : Measure ℝ).real (Iic (-d))) (-d)]
  obtain ⟨hd₂,hL,hL',_,hV⟩ := poisson_attainment_parameters d _ L _
    hd hp measureReal_nonneg hSlope hm
  refine ⟨L,hG,hJ,hd₂,hL,hL',hV,?_⟩
  by_contra! hn
  have hn' : (P : Measure ℝ) (Ioi (-d)) = 0 := le_antisymm hn bot_le
  have hAE : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -d :=
    mem_ae_iff.mpr (by simpa only [compl_Iic] using hn' : (P : Measure ℝ) (Iic (-d))ᶜ = 0)
  have hh := integral_mono_ae hI (integrable_const (-d)) hAE
  rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
  rw [(poisson_jump_mean_second κ (P : Measure ℝ) hκ hP).1] at hh
  linarith only [hh,hd]

end Diffuse
