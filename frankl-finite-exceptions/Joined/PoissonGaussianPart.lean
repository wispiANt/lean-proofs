module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.CDF
public import Joined.PoissonLawAlgebra

@[expose] public section

/-! A positive Gaussian component smooths the distribution function of
the jump law, including at the moving optimization threshold. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

def poissonGaussianLaw (α : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 α,inferInstance⟩

theorem poisson_gaussian_isJumpLaw (α : ℝ≥0) :
    IsJumpLaw ((α : ℝ≥0∞) • Measure.dirac 0) (poissonGaussianLaw α) := by
  intro t
  refine ⟨integrable_exp_mul_gaussianReal t,?_⟩
  have hm : mgf id (gaussianReal 0 α) t = Real.exp ((α:ℝ)*t^2/2) := by
    rw [mgf_id_gaussianReal]
    simp
  change mgf id (gaussianReal 0 α) t = _
  rw [hm]
  congr 1
  have h₀ : (∫ y in (0:ℝ)..1, (1-y)*Real.exp (t*y*0)) = 1/2 := by
    simp only [mul_zero,Real.exp_zero,mul_one]
    change (∫ y : ℝ in (0:ℝ)..1, (fun _ : ℝ => 1) y-id y) = _
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const]
    change (1-0)*1-(∫ y in (0:ℝ)..1, y) = _
    rw [integral_id]
    norm_num
  unfold poissonExponent
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,integral_dirac,h₀]
  ring

theorem poisson_gaussian_component (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P) :
    ∃ Q : ProbabilityMeasure ℝ, IsJumpLaw (κ.restrict ({0} : Set ℝ)ᶜ) Q ∧
      P = poissonLawSum (poissonGaussianLaw (κ {0}).toNNReal) Q := by
  let η := κ.restrict ({0} : Set ℝ)ᶜ
  let α := (κ {0}).toNNReal
  have hη : η (Icc (-1:ℝ) 1)ᶜ = 0 := le_antisymm ((Measure.restrict_le_self (μ := κ) (s := ({0} : Set ℝ)ᶜ) _).trans_eq hκ) bot_le
  obtain ⟨Q,hQ⟩ := poisson_jump_law_exists η hη
  let α₀ : Measure ℝ := (α:ℝ≥0∞) • Measure.dirac 0
  have hα₀ : α₀ = κ.restrict {0} := by
    change ((α:ℝ≥0∞) • Measure.dirac 0) = _
    rw [Measure.restrict_singleton,show (α:ℝ≥0∞) = κ {0} from ENNReal.coe_toNNReal (measure_ne_top _ _)]
  letI : IsFiniteMeasure α₀ := hα₀.symm ▸ inferInstance
  have hSup : α₀ (Icc (-1:ℝ) 1)ᶜ = 0 := by
    rw [hα₀]
    exact le_antisymm ((Measure.restrict_le_self (μ := κ) (s := {0}) _).trans_eq hκ) bot_le
  have hl := poisson_jump_law_add α₀ η hSup hη (poissonGaussianLaw α) Q (poisson_gaussian_isJumpLaw α) hQ
  have hsum : α₀+η = κ := by
    rw [hα₀]
    exact Measure.restrict_add_restrict_compl (measurableSet_singleton _)
  have hl' : IsJumpLaw κ (poissonLawSum (poissonGaussianLaw α) Q : Measure ℝ) := hsum ▸ hl
  exact ⟨Q,hQ,poisson_jump_law_unique hP hl'⟩

theorem gaussian_pdfReal_continuous (α : ℝ≥0) :
    Continuous (gaussianPDFReal 0 α) := by
  unfold gaussianPDFReal
  fun_prop

set_option maxHeartbeats 500000 in
theorem gaussian_pdfReal_upper (α : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 α x ≤ (Real.sqrt (2*Real.pi*α))⁻¹ := by
  have hn : 0 ≤ x^2 / (2*(α:ℝ)) := div_nonneg (sq_nonneg _) (by positivity)
  have he : Real.exp (-(x^2/(2*(α:ℝ)))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn)
  have hw : 0 ≤ (Real.sqrt (2*Real.pi*α))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h := mul_le_of_le_one_right hw he
  simpa only [gaussianPDFReal_def,sub_zero,neg_div] using h

theorem gaussian_tail_derivative (α : ℝ≥0) (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => (gaussianReal 0 α).real (Iic y)) (gaussianPDFReal 0 α x) x := by
  let F (x : ℝ) := (gaussianReal 0 α).real (Iic x)
  let f := gaussianPDFReal 0 α
  have hc := gaussian_pdfReal_continuous α
  have he (a b : ℝ) : F b-F a = ∫ y in a..b, f y := by
    have hF (z : ℝ) : F z = ∫ t in Iic z, f t := by
      unfold F f
      rw [measureReal_def,gaussianReal_apply_eq_integral 0 hα,
        ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    rw [hF,hF,intervalIntegral.integral_Iic_sub_Iic
      (integrable_gaussianPDFReal _ _).integrableOn (integrable_gaussianPDFReal _ _).integrableOn]
  have h := intervalIntegral.integral_hasDerivAt_right (a := x-1) (b := x)
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine (h.const_add (F (x-1))).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change F y = F (x-1)+(∫ t in (x-1)..y, f t)
  rw [← he]
  ring

theorem poisson_gaussian_tail_derivative (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (hα : κ {0} ≠ 0) :
    ∃ f : ℝ → ℝ, (∀ x, 0 < f x) ∧
      ∀ x, HasDerivAt (fun y => (P : Measure ℝ).real (Iic y)) (f x) x := by
  obtain ⟨Q,hQ,hrepr⟩ := poisson_gaussian_component κ hκ P hP
  let α := (κ {0}).toNNReal
  have hα' : α ≠ 0 := by
    intro h
    have he : (α:ℝ≥0∞) = κ {0} := ENNReal.coe_toNNReal (measure_ne_top _ _)
    rw [h,ENNReal.coe_zero] at he
    exact hα he.symm
  let F (t z : ℝ) := (gaussianReal 0 α).real (Iic (t-z))
  let f (t z : ℝ) := gaussianPDFReal 0 α (t-z)
  refine ⟨fun t => ∫ z, f t z ∂(Q : Measure ℝ),?_,?_⟩
  · intro x
    have hInt : Integrable (f x) (Q : Measure ℝ) := by
      apply (integrable_const (Real.sqrt (2*Real.pi*α))⁻¹).mono'
        ((gaussian_pdfReal_continuous α).measurable.comp
          (by fun_prop : Measurable (fun z : ℝ => x-z))).aestronglyMeasurable
      exact ae_of_all _ fun z => by
        change ‖gaussianPDFReal 0 α (x-z)‖ ≤ _
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact gaussian_pdfReal_upper _ _
    apply (integral_pos_iff_support_of_nonneg (fun z => gaussianPDFReal_nonneg _ _ _) hInt).mpr
    have hset : Function.support (f x) = Set.univ :=
      Set.eq_univ_of_forall fun z => (gaussianPDFReal_pos _ _ _ hα').ne'
    rw [hset,measure_univ]
    exact zero_lt_one
  · intro t
    have hm (x : ℝ) : Measurable (F x) := by
      change Measurable (fun z : ℝ => (gaussianReal 0 α).real (Iic (x-z)))
      simp_rw [← cdf_eq_real]
      exact (cdf (gaussianReal 0 α)).mono.measurable.comp
        (by fun_prop : Measurable (fun z : ℝ => x-z))
    have hd (z y : ℝ) : HasDerivAt (fun b => F b z) (f y z) y := by
      have hh : HasDerivAt (fun x : ℝ => x-z) 1 y := (hasDerivAt_id y).sub_const z
      have hh' := (gaussian_tail_derivative α hα' (y-z)).comp y hh
      change HasDerivAt (fun b => F b z) (f y z*1) y at hh'
      simpa only [mul_one] using hh'
    have hi : Integrable (F t) (Q : Measure ℝ) :=
      (integrable_const (1:ℝ)).mono' (hm t).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
    have hbound : ∀ᵐ z ∂(Q : Measure ℝ), ∀ x ∈ (Set.univ : Set ℝ),
        ‖f x z‖ ≤ (Real.sqrt (2*Real.pi*α))⁻¹ :=
      ae_of_all _ fun z x _ => by
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact gaussian_pdfReal_upper _ _
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (Q : Measure ℝ))
      (s := Set.univ) (F := F) (F' := f) univ_mem
      (Eventually.of_forall fun x => (hm x).aestronglyMeasurable) hi
      ((gaussian_pdfReal_continuous α).measurable.comp (by fun_prop)).aestronglyMeasurable
      hbound (integrable_const _) (ae_of_all _ fun z x _ => hd z x)
    refine h.2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change (P : Measure ℝ).real (Iic y) = ∫ z, F y z ∂(Q : Measure ℝ)
    rw [hrepr,poissonLawSum_closed_tail]
    rfl

end Diffuse
