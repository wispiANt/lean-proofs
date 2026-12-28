module

public import Joined.PoissonCutIdentities
public import Joined.PoissonCutRemainder
public import Joined.PoissonGainRatio
public import Joined.PoissonSumReorder

@[expose] public section

/-! The closed-cut Stein identity for a general law with integrable normalized jump gains. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

set_option maxHeartbeats 1600000 in
theorem poisson_cut_stein_shell (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (b f : ℝ) (hf₀ : κ {0} ≠ 0 → HasDerivAt (cdf (P : Measure ℝ)) f b)
    (n : ℕ) :
    |poissonCutMoment P b + f*κ.real {0} -
      (∫ w in poissonMarkShell (((n:ℝ)+1)⁻¹), poissonGainRatio P b w ∂κ)| ≤
      Real.sqrt (κ.real (poissonSmallJumpSet n)) := by
  let η := κ.restrict ({0} : Set ℝ)ᶜ
  let α := (κ {0}).toNNReal
  let G := poissonGaussianLaw α
  obtain ⟨W,hW,hRep⟩ := poisson_gaussian_component κ hκ P hP
  change IsJumpLaw η W at hW
  change P = poissonLawSum G W at hRep
  have hη : η (Icc (-1:ℝ) 1)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_le_self (μ := κ) (s := ({0} : Set ℝ)ᶜ) _).trans_eq hκ) bot_le
  have hα : (α:ℝ) = κ.real {0} := ENNReal.coe_toNNReal_eq_toReal _
  have hG : Integrable id (G : Measure ℝ) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hGC : poissonCutFirst G W b = -f*κ.real {0} := by
    rw [poisson_cut_gaussian]
    by_cases h0 : κ {0} = 0
    · have he : (α:ℝ) = 0 := by rw [hα,measureReal_def,h0,ENNReal.toReal_zero]
      rw [he,← hα,he,neg_zero,zero_mul,mul_zero]
    · have hα' : α ≠ 0 := by
        intro h
        have he : (α:ℝ≥0∞) = κ {0} := ENNReal.coe_toNNReal (measure_ne_top _ _)
        rw [h,ENNReal.coe_zero] at he
        exact h0 he.symm
      have hD := poisson_gaussian_convolution_tail_derivative α hα' W b
      have hd := hf₀ h0
      rw [hRep] at hd
      have hCDF : (cdf (poissonLawSum G W : Measure ℝ) : ℝ → ℝ) =
          (fun y => (poissonLawSum G W : Measure ℝ).real (Iic y)) :=
        funext (cdf_eq_real (μ := (poissonLawSum G W : Measure ℝ)))
      rw [hCDF] at hd
      rw [hD.unique hd,hα]
      ring
  let ε := ((n:ℝ)+1)⁻¹
  let S := poissonMarkShell ε
  have he : 0 < ε := by unfold ε; positivity
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have h₀ : 0 ∉ S := by
    change ¬ ε ≤ |(0:ℝ)|
    simpa only [abs_zero] using he.not_ge
  have hν : (poissonLevyMeasure η).restrict S = (poissonLevyMeasure κ).restrict S := by
    unfold poissonLevyMeasure
    rw [restrict_withDensity hS,restrict_withDensity hS,Measure.restrict_restrict hS]
    congr 1
    apply congrArg (κ.restrict)
    exact inter_eq_left.2 (fun w hw h => h₀ ((Set.mem_singleton_iff.mp h) ▸ hw))
  obtain ⟨r,Q,R,hQ,hQr,hR,hWR⟩ := poisson_shell_decomposition η hη W hW he
  rw [hν] at hQr
  let C := poissonCompound r Q
  let c := poissonAddedMean r Q
  let J := poissonLawTranslate C (-c)
  have hJ : Integrable id (J : Measure ℝ) := by
    change Integrable id ((C : Measure ℝ).map (fun x => x+(-c)))
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (poisson_compound_mark_integrable r Q hQ).add (integrable_const _)
  have hW' : W = poissonLawSum J R := by
    rw [poissonLawSum_comm J R,poissonLawSum_translate_right]
    exact hWR
  have hP' : P = poissonLawSum G (poissonLawSum J R) := hRep.trans (congrArg (poissonLawSum G) hW')
  have hP'' : P = poissonLawTranslate (poissonLawSum (poissonLawSum G R) C) (-c) := by
    rw [hP',poissonLawSum_comm J R,← poissonLawSum_assoc,poissonLawSum_translate_right]
  have hRest : η.restrict Sᶜ = κ.restrict (poissonSmallJumpSet n) := by
    rw [show η = κ.restrict ({0} : Set ℝ)ᶜ from rfl,Measure.restrict_restrict hS.compl]
    congr 1
    ext w
    change (¬ ε ≤ |w|) ∧ w ≠ 0 ↔ |w| < ε ∧ w ≠ 0
    simp only [not_le]
  rw [hRest] at hR
  have hR₂ := poisson_jump_memLp_two _ R hR
  have hR₁ := hR₂.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hMt := poisson_cut_moment_three G J R b hG hJ hR₁
  rw [← hP',← hW',hGC] at hMt
  have hf := poisson_cut_finite_jump r Q (poissonLawSum G R) hQ b
  change poissonCutFirst J (poissonLawSum G R) b =
    (r:ℝ)*∫ w, w*((poissonLawTranslate (poissonLawSum (poissonLawSum G R) C) (-c) : Measure ℝ).real (Iic (b-w)) -
      (poissonLawTranslate (poissonLawSum (poissonLawSum G R) C) (-c) : Measure ℝ).real (Iic b)) ∂(Q : Measure ℝ) at hf
  rw [← hP''] at hf
  have hSh := poisson_shell_gainRatio κ he P Q b r hQr
  rw [hf,hSh] at hMt
  have hSmallSupport : κ.restrict (poissonSmallJumpSet n) (Icc (-1:ℝ) 1)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_le_self (μ := κ) (s := poissonSmallJumpSet n) _).trans_eq hκ) bot_le
  have hv := (poisson_jump_mean_second _ (R : Measure ℝ) hSmallSupport hR).2
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def] at hv
  have hB := poisson_cut_first_abs_le R (poissonLawSum G J) b hR₂
  rw [hv] at hB
  change |poissonCutMoment P b + f*κ.real {0} -
      (∫ w in S, poissonGainRatio P b w ∂κ)| ≤ _
  convert hB using 1
  rw [hMt]
  change |-f*κ.real {0} + (∫ w in S, poissonGainRatio P b w ∂κ) +
    poissonCutFirst R (poissonLawSum G J) b + f*κ.real {0} -
    (∫ w in S, poissonGainRatio P b w ∂κ)| = _
  congr 1
  ring

theorem poisson_cut_stein (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (b f : ℝ) (hf₀ : κ {0} ≠ 0 → HasDerivAt (cdf (P : Measure ℝ)) f b)
    (hi : Integrable (poissonGainRatio P b) κ) :
    poissonCutMoment P b = -f*κ.real {0} + ∫ w, poissonGainRatio P b w ∂κ := by
  let S (n : ℕ) := poissonMarkShell (((n:ℝ)+1)⁻¹)
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hmono : Monotone S := by
    intro n m hnm w hw
    change ((m:ℝ)+1)⁻¹ ≤ |w|
    have hn : (n:ℝ) ≤ m := by exact_mod_cast hnm
    exact (inv_anti₀ (by positivity : 0 < (n:ℝ)+1)
      (by linarith only [hn] : (n:ℝ)+1 ≤ (m:ℝ)+1)).trans (show ((n:ℝ)+1)⁻¹ ≤ |w| from hw)
  have hU : (⋃ n, S n) = ({0} : Set ℝ)ᶜ := by
    ext w
    simp only [mem_iUnion,mem_compl_iff,mem_singleton_iff]
    constructor
    · rintro ⟨n,hn⟩ rfl
      have h : ((n:ℝ)+1)⁻¹ ≤ 0 := by simpa [S,poissonMarkShell] using hn
      exact (not_le_of_gt (by positivity)) h
    · intro hw
      have hw' := abs_pos.mpr hw
      obtain ⟨n,hn⟩ := exists_nat_gt (|w|⁻¹)
      refine ⟨n,?_⟩
      change ((n:ℝ)+1)⁻¹ ≤ |w|
      have hh := inv_anti₀ (inv_pos.mpr hw') (hn.le.trans (le_add_of_nonneg_right zero_le_one))
      simpa only [inv_inv] using hh
  have hLim := tendsto_setIntegral_of_monotone hSm hmono hi.integrableOn
  rw [hU] at hLim
  have hEq : (∫ w in ({0} : Set ℝ)ᶜ, poissonGainRatio P b w ∂κ) =
      ∫ w, poissonGainRatio P b w ∂κ := by
    have hz : (∫ w in ({0} : Set ℝ), poissonGainRatio P b w ∂κ) = 0 := by
      rw [integral_singleton' (poisson_gainRatio_measurable P b).stronglyMeasurable]
      simp [poissonGainRatio]
    have hc := integral_add_compl (measurableSet_singleton (0:ℝ)) hi
    rwa [hz,zero_add] at hc
  rw [hEq] at hLim
  have hT : Tendsto (fun n => Real.sqrt (κ.real (poissonSmallJumpSet n))) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (poisson_smallJumpSet_tendsto κ)
    change Tendsto (fun n => Real.sqrt (κ.real (poissonSmallJumpSet n))) atTop (𝓝 (Real.sqrt 0)) at h
    simpa only [Real.sqrt_zero] using h
  have hn := ((tendsto_const_nhds (x := poissonCutMoment P b + f*κ.real {0})).sub hLim).abs
  have hh := le_of_tendsto_of_tendsto' hn hT
    (fun n => poisson_cut_stein_shell κ hκ P hP b f hf₀ n)
  linarith only [abs_nonpos_iff.mp hh]

end Diffuse
