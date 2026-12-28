module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Joined.PoissonWeakLaw
public import Joined.Recover.WeakMoment

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Diffuse
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Window.Recover

private theorem jump_second_integrable (κ μ : Measure ℝ) (hμ : IsJumpLaw κ μ) :
    Integrable (fun x => x^2) μ := by
  have he : integrableExpSet id μ = univ := by
    ext t
    exact iff_true_intro (hμ t).1
  have ha : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by simp [he]
  exact integrable_pow_of_mem_interior_integrableExpSet ha 2

private theorem jump_laws_tight (κ : ℕ → FiniteMeasure ℝ) (μ : ℕ → ProbabilityMeasure ℝ)
    (C : ℝ≥0) (hC : ∀ i, (κ i).mass ≤ C)
    (hS : ∀ i, (κ i : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ : ∀ i, IsJumpLaw (κ i) (μ i)) :
    IsTightMeasureSet (Set.range fun i => (μ i : Measure ℝ)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases he : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => he.symm ▸ le_top⟩
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  let d := ε.toReal/((C : ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let R := Real.sqrt (1/d)
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩
  rintro _ ⟨i,rfl⟩
  have hI := jump_second_integrable _ _ (hμ i)
  have hInt : Integrable (fun x : ℝ => d*x^2) (μ i : Measure ℝ) := hI.const_mul d
  have hSet : ∀ x ∈ (Icc (-R) R)ᶜ, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (d*x^2) := by
    intro x hx
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hx' : R ≤ |x| := le_of_not_ge (fun h => hx (abs_le.mp h))
    have hs := pow_le_pow_left₀ hR hx' 2
    rw [sq_abs,Real.sq_sqrt (show 0 ≤ 1/d by positivity)] at hs
    have h := (div_le_iff₀ hd).mp hs
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [h])
  refine (meas_le_lintegral₀ (show AEMeasurable (fun x : ℝ => ENNReal.ofReal (d*x^2)) _
      by fun_prop) hSet).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => by positivity),integral_const_mul,
    (poisson_jump_mean_second _ _ (hS i) (hμ i)).2,← ENNReal.ofReal_toReal he]
  refine ENNReal.ofReal_le_ofReal (?_ : d*(κ i : Measure ℝ).real univ ≤ ε.toReal)
  have h : (κ i : Measure ℝ).real univ ≤ (C : ℝ) := by exact_mod_cast hC i
  refine (mul_le_mul_of_nonneg_left h hd.le).trans ?_
  dsimp [d]
  have hC' : (0 : ℝ) ≤ C := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (C : ℝ)+1)).mpr
  nlinarith only [hε'.le]

private def jumpClip (x : ℝ) : ℝ := max (-1) (min 1 x)

private theorem jumpClip_abs (x : ℝ) : |jumpClip x| ≤ 1 := by
  unfold jumpClip
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

private theorem jumpClip_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : jumpClip x = x := by
  rw [jumpClip,min_eq_right hx.2,max_eq_right hx.1]

private theorem jump_base_ae : ∀ᵐ y ∂poissonKernelBase, y ∈ Ioc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

local instance : IsFiniteMeasure poissonKernelBase := poissonKernelBase_finite

private noncomputable def jumpRealKernel (s w : ℝ) : ℝ :=
  ∫ y, Real.exp (s*(jumpClip w*y)) ∂poissonKernelBase

private theorem jumpRealKernel_continuous (s : ℝ) : Continuous (jumpRealKernel s) := by
  rw [continuous_iff_continuousAt]
  intro w
  apply continuousAt_of_dominated (bound := fun _ => Real.exp |s|)
  · exact Eventually.of_forall fun z => (show Measurable (fun y : ℝ =>
      Real.exp (s*(jumpClip z*y))) by fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun z => jump_base_ae.mono fun y hy => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hy.1.le]
    have hA : |jumpClip z| * y ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right (jumpClip_abs z) hy.1.le).trans (by simpa using hy.2)
    exact mul_le_of_le_one_right (abs_nonneg s) hA
  · exact integrable_const _
  · exact ae_of_all _ fun y => by
      simp only [jumpClip]
      fun_prop

private theorem jumpRealKernel_abs (s w : ℝ) :
    ‖jumpRealKernel s w‖ ≤ poissonKernelBase.real univ*Real.exp |s| := by
  unfold jumpRealKernel
  rw [mul_comm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [jump_base_ae] with y hy
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hy.1.le]
  have h := mul_le_mul_of_nonneg_right (jumpClip_abs w) hy.1.le
  apply mul_le_of_le_one_right (abs_nonneg s)
  linarith only [h,hy.2]

private noncomputable def jumpRealKernelBCF (s : ℝ) : ℝ →ᵇ ℝ :=
  ⟨⟨jumpRealKernel s,jumpRealKernel_continuous s⟩,
    ⟨2*(poissonKernelBase.real univ*Real.exp |s|),fun x y => by
      rw [dist_eq_norm]
      linarith only [norm_sub_le (jumpRealKernel s x) (jumpRealKernel s y),
        jumpRealKernel_abs s x,jumpRealKernel_abs s y]⟩⟩

set_option maxHeartbeats 600000 in
private theorem jumpExp_kernel (κ : FiniteMeasure ℝ) (hκ : (κ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    (s : ℝ) : poissonExponent κ s = s^2 * ∫ w, jumpRealKernelBCF s w ∂(κ : Measure ℝ) := by
  unfold poissonExponent
  apply congrArg (fun x : ℝ => s^2*x)
  apply integral_congr_ae
  filter_upwards [mem_ae_iff.mpr hκ] with w hw
  change (∫ y in (0 : ℝ)..1, (1-y)*Real.exp (s*y*w)) = jumpRealKernel s w
  rw [jumpRealKernel,jumpClip_eq hw,intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  unfold poissonKernelBase
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hy.2),smul_eq_mul]
  congr 2
  ring

/-- Extract the bounded-mass subsequence and identify the limit by all
exponential moments. The limit law is obtained from compactness. -/
theorem bounded_jump_law_subsequence (κ : ℕ → FiniteMeasure ℝ) (μ : ℕ → ProbabilityMeasure ℝ)
    (C : ℝ≥0) (hC : ∀ i, (κ i).mass ≤ C)
    (hS : ∀ i, (κ i : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ : ∀ i, IsJumpLaw (κ i) (μ i)) :
    ∃ (κ₀ : FiniteMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ) (f : ℕ → ℕ), StrictMono f ∧
      (κ₀ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0 ∧ IsJumpLaw κ₀ μ₀ ∧
      Tendsto (κ ∘ f) atTop (𝓝 κ₀) ∧ Tendsto (μ ∘ f) atTop (𝓝 μ₀) := by
  obtain ⟨κ₀,f,hf,hκ₀,hfT⟩ := poisson_jump_measure_subsequence κ C hC hS
  have hCompact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by
      have h := jump_laws_tight κ μ C hC hS hμ
      have he : {x : Measure ℝ | ∃ ν ∈ Set.range μ, (ν : Measure ℝ) = x} =
          Set.range (fun i => (μ i : Measure ℝ)) := by
        ext x
        constructor
        · rintro ⟨_,⟨i,rfl⟩,h⟩
          exact ⟨i,h⟩
        · rintro ⟨i,rfl⟩
          exact ⟨μ i,Set.mem_range_self i,rfl⟩
      rwa [he])
  obtain ⟨μ₀,_,g,hg,hμT⟩ := hCompact.isSeqCompact (x := μ ∘ f)
    (fun i => subset_closure (Set.mem_range_self (f i)))
  let j := f ∘ g
  have hκT : Tendsto (κ ∘ j) atTop (𝓝 κ₀) := hfT.comp hg.tendsto_atTop
  refine ⟨κ₀,μ₀,j,hf.comp hg,hκ₀,?_,hκT,hμT⟩
  intro s
  let u (x : ℝ) := Real.exp (s*x)
  let V := Real.exp ((2*s)^2*((C : ℝ)*(Real.exp |2*s|/2)))
  have hU (x : ℝ) : u x^2 = Real.exp ((2*s)*x) := by
    dsimp [u]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hInt (i : ℕ) : Integrable (fun x => u x^2) ((μ ∘ j) i : Measure ℝ) := by
    simp_rw [hU]
    exact (hμ (j i) (2*s)).1
  have hBound (i : ℕ) : (∫ x, u x^2 ∂((μ ∘ j) i : Measure ℝ)) ≤ V := by
    simp_rw [hU,Function.comp_apply]
    rw [(hμ (j i) (2*s)).2]
    apply Real.exp_le_exp.mpr
    have h := (poissonExponent_abs_bound (κ (j i)) (hS (j i)) (2*s)).2
    have hm : (κ (j i) : Measure ℝ).real univ ≤ (C : ℝ) := by exact_mod_cast hC (j i)
    exact h.trans (by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (sq_nonneg _))
  obtain ⟨hInt₀,hT⟩ := weak_moment_limit (μ ∘ j) μ₀ hμT u (by dsimp [u]; fun_prop)
    (fun _ => Real.exp_nonneg _) V (Real.exp_nonneg _) hInt hBound
  refine ⟨hInt₀,tendsto_nhds_unique hT ?_⟩
  have he := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hκT (jumpRealKernelBCF s)
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (he.const_mul (s^2))
  simp only [Function.comp_apply,← jumpExp_kernel _ hκ₀] at ht
  refine ht.congr ?_
  intro i
  change Real.exp (s^2 * ∫ x, jumpRealKernelBCF s x ∂(κ (j i) : Measure ℝ)) =
    ∫ x, Real.exp (s*x) ∂(μ (j i) : Measure ℝ)
  rw [← jumpExp_kernel _ (hS (j i))]
  exact (hμ (j i) s).2.symm

end Window.Recover
