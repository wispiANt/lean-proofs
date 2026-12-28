module

import Mathlib.MeasureTheory.Measure.Prokhorov
public import Joined.PoissonApproximation
public import Joined.PoissonWeakLaw
public import Joined.PoissonWeakMGF

@[expose] public section

/-! Existence of the jump law for every finite squared-jump measure. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

private theorem jump_law_compact_interval_tail (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ)
    (hP : IsJumpLaw κ P) (R : ℝ) (hR : 0 < R) :
    (P : Measure ℝ).real (Icc (-R) R)ᶜ ≤ κ.real univ/R^2 := by
  have hi : Integrable (fun x : ℝ => x^2) (P : Measure ℝ) :=
    integrable_pow_of_integrable_exp_mul (X := id) (by norm_num : (1:ℝ) ≠ 0)
      (hP 1).1 (hP (-1)).1 2
  have h := setIntegral_ge_of_const_le_real (μ := (P : Measure ℝ))
    (c := R^2) (s := (Icc (-R) R)ᶜ) measurableSet_Icc.compl (measure_ne_top _ _)
    (fun x hx => by
      simp only [mem_compl_iff,mem_Icc,not_and_or,not_le] at hx
      rcases hx with hx|hx
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ -x+R by linarith only [hx,hR])]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ x+R by linarith only [hx,hR])]) hi.integrableOn
  have hm := setIntegral_le_integral (s := (Icc (-R) R)ᶜ) hi (ae_of_all _ fun x => sq_nonneg x)
  have hs := (poisson_jump_mean_second κ (P : Measure ℝ) hκ hP).2
  rw [← hs]
  exact (le_div_iff₀ (sq_pos_of_ne_zero hR.ne')).mpr ((mul_comm _ _).le.trans (h.trans hm))

private theorem poisson_cut_laws_subsequence (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ℕ → ProbabilityMeasure ℝ)
    (hP : ∀ i, IsJumpLaw (poissonCutMeasure κ i) (P i)) :
    ∃ Q : ProbabilityMeasure ℝ, ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (P ∘ f) atTop (𝓝 Q) := by
  let R (n : ℕ) : ℝ := (n:ℝ)+1
  let K (n : ℕ) := Icc (-(R n)) (R n)
  let u (n : ℕ) : ℝ≥0 := (κ.real univ/(R n)^2).toNNReal
  have hu : Tendsto u atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => R n) atTop atTop := tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have hinv := (tendsto_inv_atTop_zero.comp hlim).pow 2
    have he := hinv.const_mul (κ.real univ)
    simpa only [u,div_eq_mul_inv,inv_pow,Function.comp_apply,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,Real.toNNReal_zero] using tendsto_real_toNNReal he
  have hK := (isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := K) hu (fun _ => isCompact_Icc) (Or.inl inferInstance)).isSeqCompact
  obtain ⟨Q,_,f,hf,hT⟩ := hK (x := P) (fun i n => by
    have hR : 0 < R n := by unfold R; positivity
    have hBound := jump_law_compact_interval_tail _ (poissonCutMeasure_support κ hκ i)
      (P i) (hP i) _ hR
    have hm : (poissonCutMeasure κ i).real univ ≤ κ.real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (poissonCutMeasure_le κ i _)
    have h := hBound.trans (div_le_div_of_nonneg_right hm (sq_nonneg _))
    rw [← ENNReal.coe_le_coe,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
    rw [ENNReal.coe_toReal,Real.coe_toNNReal _ (by positivity)]
    exact h)
  exact ⟨Q,f,hf,hT⟩

theorem poisson_jump_law_exists (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) :
    ∃ P : ProbabilityMeasure ℝ, IsJumpLaw κ P := by
  choose P hP using poissonCutMeasure_exists κ hκ
  obtain ⟨Q,f,hf,hQ⟩ := poisson_cut_laws_subsequence κ hκ P hP
  refine ⟨Q,fun t => ?_⟩
  let g (x : ℝ) := Real.exp (t*x)
  have hg : Continuous g := by unfold g; fun_prop
  have hgn (x : ℝ) : 0 ≤ g x := Real.exp_nonneg _
  have h₂ (x : ℝ) : g x^2 = Real.exp ((2*t)*x) := by
    change Real.exp (t*x)^2 = _
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hP₂ (i : ℕ) : Integrable (fun x => g x^2) (P (f i) : Measure ℝ) := by
    simp_rw [h₂]
    exact (hP (f i) (2*t)).1
  let B := Real.exp ((2*t)^2 * (κ.real univ*(Real.exp |2*t|/2)))
  have hB (i : ℕ) : (∫ x, g x^2 ∂(P (f i) : Measure ℝ)) ≤ B := by
    simp_rw [h₂]
    rw [(hP (f i) (2*t)).2]
    apply Real.exp_le_exp.mpr
    refine (poissonExponent_abs_bound _ (poissonCutMeasure_support κ hκ (f i)) _).2.trans ?_
    have hm : (poissonCutMeasure κ (f i)).real univ ≤ κ.real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (poissonCutMeasure_le κ (f i) _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (sq_nonneg _)
  have hm : Tendsto (fun i => ∫ x, g x ∂(P (f i) : Measure ℝ)) atTop
      (𝓝 (Real.exp (poissonExponent κ t))) := by
    change Tendsto (fun i => ∫ x, Real.exp (t*x) ∂(P (f i) : Measure ℝ)) atTop _
    simp_rw [(hP _ t).2]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((poissonCutMeasure_exponent_tendsto κ hκ t).comp hf.tendsto_atTop)
  exact weak_limit_integral_of_square_bound (P ∘ f) Q hQ g hg hgn
    (fun i => (hP (f i) t).1) hP₂ B _ (Real.exp_nonneg _) hB hm

end Diffuse
