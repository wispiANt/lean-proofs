module

import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Joined.PoissonComplexLimit

@[expose] public section

/-! Weak convergence of the bounded squared-jump measures and their laws. -/

open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

namespace Diffuse

local instance : IsFiniteMeasure poissonKernelBase := poissonKernelBase_finite

private def poissonFrequency (t w : ℝ) : ℂ :=
  ∫ y : ℝ, Complex.exp (((t : ℂ)*I)*((w*y : ℝ) : ℂ)) ∂poissonKernelBase

private theorem poissonFrequency_norm (t w : ℝ) :
    ‖poissonFrequency t w‖ ≤ poissonKernelBase.real univ := by
  unfold poissonFrequency
  simpa only [one_mul] using norm_integral_le_of_norm_le_const (C := 1) (ae_of_all poissonKernelBase fun y => by
    rw [show (t : ℂ)*I*((w*y : ℝ) : ℂ) = (↑(t*(w*y)) : ℂ)*I by push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I])

private theorem poissonFrequency_continuous (t : ℝ) :
    Continuous (poissonFrequency t) := by
  rw [continuous_iff_continuousAt]
  intro w
  apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun w => (show Measurable (fun y : ℝ =>
      Complex.exp (((t : ℂ)*I)*((w*y : ℝ) : ℂ))) by fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun w => ae_of_all _ fun y => by
      rw [show (t : ℂ)*I*((w*y : ℝ) : ℂ) = (↑(t*(w*y)) : ℂ)*I by push_cast; ring]
      rw [Complex.norm_exp_ofReal_mul_I]
  · exact integrable_const _
  · exact ae_of_all _ fun y => show ContinuousAt (fun z : ℝ =>
      Complex.exp (((t : ℂ)*I)*((z*y : ℝ) : ℂ))) w by fun_prop

private def poissonFrequencyBCF (t : ℝ) : ℝ →ᵇ ℂ :=
  ⟨⟨poissonFrequency t,poissonFrequency_continuous t⟩,
    ⟨2*poissonKernelBase.real univ,fun x y => by
      rw [dist_eq_norm]
      linarith [norm_sub_le (poissonFrequency t x) (poissonFrequency t y),
        poissonFrequency_norm t x,poissonFrequency_norm t y]⟩⟩

private theorem poissonFrequency_mgf (κ : FiniteMeasure ℝ) (t : ℝ) :
    complexMGF id (poissonKernelMeasure (κ : Measure ℝ)) ((t : ℂ)*I) =
      ∫ w, poissonFrequencyBCF t w ∂(κ : Measure ℝ) := by
  unfold complexMGF poissonKernelMeasure
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq]
  rw [integral_prod]
  · rfl
  · apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun p => by
      rw [show (t : ℂ)*I*((p.1*p.2 : ℝ) : ℂ) = (↑(t*(p.1*p.2)) : ℂ)*I by push_cast; ring]
      rw [Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 500000 in
/-- Weak convergence of squared-jump measures implies weak convergence
of any corresponding laws specified by (5.1). -/
theorem poisson_jump_law_weak_limit (κ : ℕ → FiniteMeasure ℝ) (κ₀ : FiniteMeasure ℝ)
    (μ : ℕ → ProbabilityMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ)
    (hk : Tendsto κ atTop (𝓝 κ₀))
    (hs : ∀ i, (κ i : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hs₀ : (κ₀ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ : ∀ i, IsJumpLaw (κ i) (μ i)) (hμ₀ : IsJumpLaw κ₀ μ₀) :
    Tendsto μ atTop (𝓝 μ₀) := by
  apply (ProbabilityMeasure.tendsto_iff_tendsto_charFun (μ := μ) (μ₀ := μ₀)).mpr
  intro t
  have h := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hk (poissonFrequencyBCF t)
  have he (k : FiniteMeasure ℝ) (p : ProbabilityMeasure ℝ)
      (hsup : (k : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0) (hp : IsJumpLaw k p) :
      charFun (p : Measure ℝ) t =
        Complex.exp (((t : ℂ)*I)^2 * ∫ w, poissonFrequencyBCF t w ∂(k : Measure ℝ)) := by
    rw [← complexMGF_id_mul_I t, poisson_complex_mgf _ _ hsup hp, poissonFrequency_mgf]
  simp_rw [he (κ _) (μ _) (hs _) (hμ _), he κ₀ μ₀ hs₀ hμ₀]
  exact Complex.continuous_exp.continuousAt.tendsto.comp (h.const_mul _)

/-- Bounded mass yields a weakly convergent subsequence whose limiting
squared-jump measure still has the original compact support. -/
theorem poisson_jump_measure_subsequence (κ : ℕ → FiniteMeasure ℝ) (C : ℝ≥0)
    (hC : ∀ i, (κ i).mass ≤ C) (hs : ∀ i, (κ i : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∃ (κ₀ : FiniteMeasure ℝ) (f : ℕ → ℕ), StrictMono f ∧
      (κ₀ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0 ∧ Tendsto (κ ∘ f) atTop (𝓝 κ₀) := by
  classical
  let K := Icc (-1 : ℝ) 1
  let Δ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let P (i : ℕ) : ProbabilityMeasure ℝ :=
    if κ i = 0 then Δ else (κ i).normalize
  have hP (i : ℕ) : (P i : Measure ℝ) Kᶜ = 0 := by
    by_cases h : κ i = 0
    · have hzero : (0 : ℝ) ∉ Kᶜ := by simp [K]
      have hP : P i = Δ := ite_eq_left h
      rw [hP]
      change Measure.dirac (0:ℝ) Kᶜ = 0
      simp [Measure.dirac_apply', show MeasurableSet Kᶜ from measurableSet_Icc.compl, hzero]
    · have he : P i = (κ i).normalize := ite_eq_right h
      rw [he, FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ h]
      simp [hs i, K]
  have hre (i : ℕ) : κ i = (κ i).mass • (P i).toFiniteMeasure := by
    by_cases h : κ i = 0
    · simp [P,h]
    · simpa [P,h] using (κ i).self_eq_mass_smul_normalize
  have hc := (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ => K) (u := fun _ => 0) tendsto_const_nhds
    (fun _ => isCompact_Icc) (Or.inl inferInstance)).isSeqCompact
  obtain ⟨P₀,h₀,f,hf,hPf⟩ := hc (x := P) (fun i n => by
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hP i]
    simp)
  have hc' : IsSeqCompact (Icc (0 : ℝ≥0) C) := isCompact_Icc.isSeqCompact
  obtain ⟨m₀,_,g,hg,hgT⟩ := hc' (x := fun i => (κ (f i)).mass)
    (fun i => ⟨by positivity,hC (f i)⟩)
  let κ₀ := m₀ • P₀.toFiniteMeasure
  have h₀' : (P₀ : Measure ℝ) Kᶜ = 0 := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast le_zero_iff.mp (h₀ 0)
  refine ⟨κ₀, f ∘ g,hf.comp hg,?_,?_⟩
  · change ((m₀ • P₀.toFiniteMeasure : FiniteMeasure ℝ) : Measure ℝ) Kᶜ = 0
    rw [FiniteMeasure.toMeasure_smul, Measure.coe_nnreal_smul_apply]
    change (m₀ : ℝ≥0∞) * (P₀ : Measure ℝ) Kᶜ = 0
    simp [h₀']
  · have hPf' := ProbabilityMeasure.toFiniteMeasure_continuous.tendsto P₀ |>.comp
      (hPf.comp hg.tendsto_atTop)
    have he : (κ ∘ (f ∘ g)) = fun i => (κ (f (g i))).mass • (P (f (g i))).toFiniteMeasure :=
      funext fun i => hre _
    rw [he]
    exact hgT.smul hPf'

end Diffuse
