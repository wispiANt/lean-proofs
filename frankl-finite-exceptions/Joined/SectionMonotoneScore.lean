module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Joined.SectionCarrierLimit
public import Joined.SectionMomentSecant

@[expose] public section

/-! Matching the Gaussian first moment to the coefficients of the test. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace symmDiff
noncomputable section

namespace Diffuse

theorem section_move_cdf (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (hG : Continuous G)
    (hMono : ∀ i, Monotone (F i))
    (hF : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (G x)))
    (t : ℕ → ℝ) (x : ℝ) (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun i => F i (t i)) atTop (𝓝 (G x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
      (hG.continuousAt (x := x) |>.eventually (lt_mem_nhds ha))
    have hlt : x-δ/2 < x := by linarith only [hδ]
    have hg : a < G (x-δ/2) := hb (by
      rw [Metric.mem_ball,Real.dist_eq,show x-δ/2-x = -(δ/2) by ring,abs_neg,
        abs_of_pos (by positivity)]
      linarith only [hδ])
    filter_upwards [(hF (x-δ/2)).eventually (lt_mem_nhds hg),ht.eventually (lt_mem_nhds hlt)] with i hi hj
    exact hi.trans_le (hMono i hj.le)
  · intro a ha
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
      (hG.continuousAt (x := x) |>.eventually (gt_mem_nhds ha))
    have hlt : x < x+δ/2 := by linarith only [hδ]
    have hg : G (x+δ/2) < a := hb (by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
      linarith only [hδ])
    filter_upwards [(hF (x+δ/2)).eventually (gt_mem_nhds hg),ht.eventually (gt_mem_nhds hlt)] with i hi hj
    exact (hMono i hj.le).trans_lt hi

private theorem section_bounded_cut_cdf_error (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (hG : Continuous G)
    (hMono : ∀ i, Monotone (F i))
    (hF : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (G x)))
    (t : ℕ → ℝ) (a b : ℝ) (ht : ∀ i, t i ∈ Icc a b) :
    Tendsto (fun i => F i (t i)-G (t i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  have hf : ∃ᶠ i in atTop, ¬ dist (F i (t i)-G (t i)) 0 < ε := by
    simpa only [Filter.Frequently,not_not] using h
  obtain ⟨u,hu,hbad⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq (x := t ∘ u) (fun i => ht (u i))
  let a₀ := u ∘ φ
  have ha₀ : Tendsto a₀ atTop atTop := hu.comp hφ.tendsto_atTop
  have ht₀ : Tendsto (t ∘ a₀) atTop (𝓝 x) := hx
  have hsub := section_move_cdf (F ∘ a₀) G hG (fun j => hMono (a₀ j))
    (fun y => (hF y).comp ha₀) (t ∘ a₀) x ht₀
  have hdiff := hsub.sub (hG.continuousAt.tendsto.comp ht₀)
  rw [sub_self] at hdiff
  obtain ⟨i,hi⟩ := ((Metric.tendsto_nhds.mp hdiff) ε hε).exists
  exact hbad (φ i) hi

set_option maxHeartbeats 700000 in
theorem section_test_moment_limit {T : ℕ → Type*} [∀ i, Fintype (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, DiscreteMeasurableSpace (T i)]
    {M : ℕ → ℕ} (π : ∀ i, PMF (T i)) (z : ∀ i, T i → ℝ) (v : ∀ i, Vec (M i))
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hCDF : ∀ a, Tendsto (fun i => ((π i).toMeasure.prod (stdGaussian (Vec (M i)))).real
      (sectionTestSet (z i) (v i) a)) atTop (𝓝 (cdf (gaussianReal 0 1) a))) :
    Tendsto (fun i => ‖(∫ x in sectionTestSet (z i) (v i) 0,
      x.2 ∂(π i).toMeasure.prod (stdGaussian (Vec (M i)))) +
        gaussianPDFReal 0 1 0 • v i‖) atTop (𝓝 0) := by
  let γ := gaussianReal 0 1
  let G (x : ℝ) := cdf γ x
  let d := gaussianPDFReal 0 1 0
  let C := (Real.sqrt (2*Real.pi))⁻¹
  let Q (i : ℕ) := (π i).toMeasure.prod (stdGaussian (Vec (M i)))
  let F (i : ℕ) (a : ℝ) := (Q i).real (sectionTestSet (z i) (v i) a)
  let m (i : ℕ) := ∫ x in sectionTestSet (z i) (v i) 0, x.2 ∂Q i
  have hc : Continuous G := by
    letI : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    exact continuous_iff_continuousAt.mpr fun x => cdf_continuousAt_of_null_singletons γ x
  have hm : ∀ i, Monotone (F i) := fun i _ _ hab =>
    measureReal_mono (fun _ hx => (show _ ≤ _ from hx).trans hab)
  have hd : HasDerivAt G d 0 := by
    simp only [G,γ,cdf_eq_real]
    exact gaussian_tail_derivative 1 one_ne_zero 0
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun i => ha.trans_le (norm_nonneg _)),?_⟩
  intro ε hε
  have hSlope := hd.tendsto_slope_zero_right
  have hSlope' : ∀ᶠ x in 𝓝[>] (0:ℝ), |(G x-G 0)/x-d| < ε/3 := by
    simpa only [Real.dist_eq,zero_add,smul_eq_mul,mul_comm,div_eq_mul_inv] using
      (Metric.tendsto_nhds.mp hSlope) (ε/3) (by positivity)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hSlope'
  let h := min (δ/2) (ε/(6*(C+1)))
  have hC : 0 ≤ C := by unfold C; positivity
  have hh : 0 < h := lt_min (by positivity) (div_pos hε (by positivity))
  have hhδ : h < δ := (min_le_left _ _).trans_lt (by linarith only [hδ])
  have hhC : C*h < ε/3 := by
    have H := min_le_right (δ/2) (ε/(6*(C+1)))
    have H := (le_div_iff₀ (by positivity : 0 < 6*(C+1))).mp H
    nlinarith only [H,hh,hε]
  have he (i : ℕ) (hi : ‖v i‖ ≠ 0) :
      |(G (h*‖v i‖)-G 0)/h-d*‖v i‖| < ε/3 := by
    have hpos : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) hi.symm
    have hb : h*‖v i‖ ∈ Metric.ball 0 δ ∩ Ioi (0:ℝ) := by
      refine ⟨?_,mul_pos hh hpos⟩
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (mul_pos hh hpos)]
      exact (mul_le_of_le_one_right hh.le (hv i)).trans_lt hhδ
    have hq := hδ' hb
    have hr : (G (h*‖v i‖)-G 0)/h-d*‖v i‖ =
      ((G (h*‖v i‖)-G 0)/(h*‖v i‖)-d)*‖v i‖ := by field_simp
    rw [hr,abs_mul,abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv i)).trans_lt hq
  have hMove := section_bounded_cut_cdf_error F G hc hm hCDF (fun i => h*‖v i‖) 0 h
    (fun i => ⟨mul_nonneg hh.le (norm_nonneg _),mul_le_of_le_one_right hh.le (hv i)⟩)
  have hZero : Tendsto (fun i => F i 0-G 0) atTop (𝓝 0) := by
    have hF : Tendsto (fun i => F i 0) atTop (𝓝 (G 0)) := hCDF 0
    simpa only [sub_self] using hF.sub_const (G 0)
  have hErr := (hMove.sub hZero).div_const h
  rw [sub_self,zero_div] at hErr
  filter_upwards [(Metric.tendsto_nhds.mp hErr) (ε/3) (by positivity)] with i hi
  by_cases hn : ‖v i‖ = 0
  · have hz : v i = 0 := norm_eq_zero.mp hn
    have hT : sectionTestSet (z i) (v i) 0 = {t : T i | z i t ≤ 0} ×ˢ Set.univ := by
      ext x
      simp [sectionTestSet,hz]
    have hμ : (Q i).restrict (sectionTestSet (z i) (v i) 0) =
      ((π i).toMeasure.restrict {t | z i t ≤ 0}).prod (stdGaussian (Vec (M i))) := by
      rw [hT]
      change (_ : Measure (T i × Vec (M i))) = _
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    change ‖m i+d • v i‖ < ε
    rw [hz,smul_zero,add_zero]
    change ‖∫ x : T i × Vec (M i), x.2 ∂(Q i).restrict (sectionTestSet (z i) (v i) 0)‖ < ε
    rw [hμ,integral_prod]
    · simp only [integral_id_stdGaussian,integral_zero,norm_zero,hε]
    · exact (IsGaussian.integrable_id (μ := stdGaussian (Vec (M i)))).comp_snd _
  let e := ‖v i‖⁻¹ • v i
  have he₀ : ‖e‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp hn)
  let b := ∑ τ, ((π i) τ).toReal*gaussianPDFReal 0 1 ((0-z i τ)/‖v i‖)
  have hm₀ : m i = -b • e := section_test_first_moment (π i) (z i) (v i) hn 0
  have hv₀ : v i = ‖v i‖ • e := by simp [e,smul_smul,hn]
  have hs := section_test_moment_secant (π i) (z i) (v i) hn h hh
  change |(F i (h*‖v i‖)-F i 0)/h+⟪e,m i⟫| ≤ C*h at hs
  rw [hm₀,real_inner_smul_right,real_inner_self_eq_norm_sq,he₀,one_pow,mul_one,
    ← sub_eq_add_neg] at hs
  have hi' : |(F i (h*‖v i‖)-F i 0)/h-(G (h*‖v i‖)-G 0)/h| < ε/3 := by
    rw [Real.dist_eq,sub_zero] at hi
    convert hi using 2
    ring
  change ‖m i+d • v i‖ < ε
  have hnorm : ‖m i+d • v i‖ = |-b+d*‖v i‖| := by
    have hD : d • v i = (d*‖v i‖) • e := by
      rw [← smul_smul,← hv₀]
    rw [hm₀,hD,← add_smul,norm_smul,he₀,mul_one,Real.norm_eq_abs]
  rw [hnorm]
  have ha := abs_add_le (d*‖v i‖-(G (h*‖v i‖)-G 0)/h)
    ((G (h*‖v i‖)-G 0)/h-(F i (h*‖v i‖)-F i 0)/h)
  have hb := abs_add_le (d*‖v i‖-(F i (h*‖v i‖)-F i 0)/h)
    ((F i (h*‖v i‖)-F i 0)/h-b)
  rw [sub_add_sub_cancel] at ha hb
  rw [abs_sub_comm (d*‖v i‖) ((G (h*‖v i‖)-G 0)/h),
    abs_sub_comm ((G (h*‖v i‖)-G 0)/h) ((F i (h*‖v i‖)-F i 0)/h)] at ha
  have hp := he i hn
  rw [show -b+d*‖v i‖ = d*‖v i‖-b by ring]
  calc
    _ ≤ |d*‖v i‖-(F i (h*‖v i‖)-F i 0)/h| +
        |(F i (h*‖v i‖)-F i 0)/h-b| := hb
    _ ≤ |(G (h*‖v i‖)-G 0)/h-d*‖v i‖| +
        |(F i (h*‖v i‖)-F i 0)/h-(G (h*‖v i‖)-G 0)/h| +
        |(F i (h*‖v i‖)-F i 0)/h-b| := add_le_add_left ha _
    _ < ε := by linarith only [hp,hi',hs,hhC]

end Diffuse
