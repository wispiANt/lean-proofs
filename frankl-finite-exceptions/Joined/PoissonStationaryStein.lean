module

public import Joined.PoissonCutIdentities
public import Joined.PoissonCutRemainder
public import Joined.PoissonShellMoment
public import Joined.PoissonSumReorder

@[expose] public section

/-! The moment equality of Step 3 at a stationary closed cut. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

set_option maxHeartbeats 1600000 in
theorem poisson_stationary_cut_moment (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (b L : ℝ) (hL₀ : κ {0} ≠ 0 → HasDerivAt (cdf (P : Measure ℝ)) L b)
    (hL : ∀ᵐ w ∂poissonLevyMeasure κ,
      cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    poissonCutMoment P b = -L*κ.real univ := by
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
  have hGC : poissonCutFirst G W b = -L*κ.real {0} := by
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
      have hd := hL₀ h0
      rw [hRep] at hd
      have hCDF : (cdf (poissonLawSum G W : Measure ℝ) : ℝ → ℝ) =
          (fun y => (poissonLawSum G W : Measure ℝ).real (Iic y)) :=
        funext (cdf_eq_real (μ := (poissonLawSum G W : Measure ℝ)))
      rw [hCDF] at hd
      rw [hD.unique hd,hα]
      ring
  have hApprox (n : ℕ) :
      |poissonCutMoment P b + L*κ.real univ| ≤
        Real.sqrt (κ.real (poissonSmallJumpSet n)) + |L| *κ.real (poissonSmallJumpSet n) := by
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
    have hSh := poisson_stationary_shell_integral κ he P Q b L r hQ hQr
      (ae_restrict_of_ae hL)
    rw [hf,hSh] at hMt
    have hSmallSupport : κ.restrict (poissonSmallJumpSet n) (Icc (-1:ℝ) 1)ᶜ = 0 :=
      le_antisymm ((Measure.restrict_le_self (μ := κ) (s := poissonSmallJumpSet n) _).trans_eq hκ) bot_le
    have hv := (poisson_jump_mean_second _ (R : Measure ℝ) hSmallSupport hR).2
    rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def] at hv
    have hB := poisson_cut_first_abs_le R (poissonLawSum G J) b hR₂
    rw [hv] at hB
    have hmass := poisson_shell_nonzero_mass κ n
    change κ.real {0} + κ.real S + κ.real (poissonSmallJumpSet n) = κ.real univ at hmass
    rw [hMt,← hmass, show -L*κ.real {0} + -L*κ.real S + poissonCutFirst R (poissonLawSum G J) b +
      L*(κ.real {0}+κ.real S+κ.real (poissonSmallJumpSet n)) =
      poissonCutFirst R (poissonLawSum G J) b + L*κ.real (poissonSmallJumpSet n) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_nonneg measureReal_nonneg]; gcongr)
  have hz := poisson_smallJumpSet_tendsto κ
  have hlim : Tendsto (fun n => Real.sqrt (κ.real (poissonSmallJumpSet n)) +
      |L| *κ.real (poissonSmallJumpSet n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,add_zero,Function.comp_apply] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hz).add (hz.const_mul |L|)
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hApprox
  linarith only [abs_nonpos_iff.mp hh]

end Diffuse
