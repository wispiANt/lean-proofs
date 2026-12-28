module

import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.ComplexMGF
public import Joined.ExponentEnvelope

@[expose] public section

/-! Entire extension of (5.1) for a general bounded squared-jump measure. -/

open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal Topology

noncomputable section

namespace Diffuse

def poissonKernelBase : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity (fun y => ENNReal.ofReal (1-y))

private instance : IsFiniteMeasure poissonKernelBase := by
  unfold poissonKernelBase
  apply isFiniteMeasure_withDensity
  have h : (∫⁻ y : ℝ in Ioc 0 1, ENNReal.ofReal (1-y)) ≤ ∫⁻ _y : ℝ in Ioc 0 1, (1 : ℝ≥0∞) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [hy.1])
  exact (h.trans_lt (by simp)).ne

theorem poissonKernelBase_finite : IsFiniteMeasure poissonKernelBase := inferInstance

private theorem poissonKernelBase_support : ∀ᵐ y ∂poissonKernelBase, y ∈ Ioc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

/-- The finite positive measure representing the integrated remainder
in the exponential kernel. -/
def poissonKernelMeasure (κ : Measure ℝ) : Measure ℝ :=
  (κ.prod poissonKernelBase).map (fun p => p.1*p.2)

theorem kernelProduct_support (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ p : ℝ × ℝ ∂κ.prod poissonKernelBase, |p.1*p.2| ≤ 1 := by
  have hm : MeasurableSet {p : ℝ × ℝ | |p.1*p.2| ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [mem_ae_iff.mpr hκ] with w hw
  filter_upwards [poissonKernelBase_support] with y hy
  rw [abs_mul, abs_of_nonneg hy.1.le]
  exact (mul_le_mul_of_nonneg_right (abs_le.mpr hw) hy.1.le).trans (by simpa using hy.2)

private theorem poissonKernel_exp_integrable (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (s : ℝ) :
    Integrable (fun p : ℝ × ℝ => Real.exp (s*(p.1*p.2))) (κ.prod poissonKernelBase) := by
  apply (integrable_const (Real.exp |s|)).mono' (by fun_prop)
  filter_upwards [kernelProduct_support κ hκ] with p hp
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hp)

theorem poissonKernel_mgf (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (s : ℝ) :
    poissonExponent κ s = s^2 * mgf id (poissonKernelMeasure κ) s := by
  unfold poissonExponent mgf poissonKernelMeasure
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq]
  rw [integral_prod _ (poissonKernel_exp_integrable κ hκ s)]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  unfold poissonKernelBase
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hy.2), smul_eq_mul, mul_right_comm s, mul_assoc]

theorem poissonKernel_integrableExpSet (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) :
    integrableExpSet id (poissonKernelMeasure κ) = univ := by
  ext s
  apply iff_true_intro
  unfold poissonKernelMeasure
  exact (integrable_map_measure (by fun_prop :
    AEStronglyMeasurable (fun y : ℝ => Real.exp (s*id y)) _) (by fun_prop)).mpr
    (poissonKernel_exp_integrable κ hκ s)

/-- The moment-generating identity extends to all complex arguments.
The exponential remainder measure avoids singular factors at zero. -/
theorem poisson_complex_mgf (κ μ : Measure ℝ) [IsFiniteMeasure κ] [IsProbabilityMeasure μ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (hμ : IsJumpLaw κ μ) (z : ℂ) :
    complexMGF id μ z =
      Complex.exp (z^2 * complexMGF id (poissonKernelMeasure κ) z) := by
  let ρ := poissonKernelMeasure κ
  have h₀ : integrableExpSet id μ = univ := by
    ext t
    exact iff_true_intro (hμ t).1
  have h₁ := poissonKernel_integrableExpSet κ hκ
  have hμa : AnalyticOnNhd ℂ (complexMGF id μ) univ := by
    simpa [h₀] using (analyticOnNhd_complexMGF (X := id) (μ := μ))
  have hρa : AnalyticOnNhd ℂ (complexMGF id ρ) univ := by
    simpa [ρ,h₁] using (analyticOnNhd_complexMGF (X := id) (μ := ρ))
  have hf : AnalyticOnNhd ℂ (fun w : ℂ => Complex.exp (w^2*complexMGF id ρ w)) univ := by
    intro w hw
    exact (((analyticAt_id.pow 2).mul (hρa w hw)).cexp)
  have hr (t : ℝ) : complexMGF id μ (t : ℂ) =
      Complex.exp ((t : ℂ)^2 * complexMGF id ρ (t : ℂ)) := by
    rw [complexMGF_ofReal, complexMGF_ofReal]
    have hm : mgf id μ t = Real.exp (poissonExponent κ t) := (hμ t).2
    rw [hm, poissonKernel_mgf κ hκ t]
    push_cast
    rfl
  have he : ∃ᶠ t : ℝ in 𝓝[≠] 0, complexMGF id μ (t : ℂ) =
      Complex.exp ((t : ℂ)^2 * complexMGF id ρ (t : ℂ)) := .of_forall hr
  have he' : ∃ᶠ w : ℂ in 𝓝[≠] 0, complexMGF id μ w =
      Complex.exp (w^2 * complexMGF id ρ w) := by
    rw [frequently_iff_seq_forall] at he ⊢
    obtain ⟨xs, hx, hxs⟩ := he
    refine ⟨fun n => (xs n : ℂ), ?_, hxs⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    constructor
    · simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hx.1
    · simpa using hx.2
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hμa hf
    isPreconnected_univ (mem_univ (0 : ℂ)) he' (mem_univ z)

end Diffuse
