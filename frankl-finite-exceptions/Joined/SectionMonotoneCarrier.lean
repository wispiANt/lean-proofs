module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Joined.SectionClipControl
public import Joined.SectionMonotoneScore

@[expose] public section

/-! A monotone centered normal fitted to the enlarged typed carrier. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal RealInnerProductSpace symmDiff
noncomputable section

namespace Diffuse

private theorem section_fiber_moment {T : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] {M : ℕ} (π : PMF T) (E : Set (T × Vec M))
    (hE : MeasurableSet E) :
    (∫ x in E, x.2 ∂π.toMeasure.prod (stdGaussian (Vec M))) =
      ∑ τ, (π τ).toReal • ∫ g in Prod.mk τ ⁻¹' E, g ∂stdGaussian (Vec M) := by
  let γ := stdGaussian (Vec M)
  have hi : Integrable (fun x : Vec M => x) γ := IsGaussian.integrable_id
  rw [← integral_indicator hE,integral_prod _ ((hi.comp_snd π.toMeasure).indicator hE),
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro τ _
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  congr 1
  have hτ : MeasurableSet (Prod.mk τ ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator hτ]
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change E.indicator Prod.snd (τ,g) = (Prod.mk τ ⁻¹' E).indicator id g
    by_cases h : (τ,g) ∈ E
    · rw [indicator_of_mem h,indicator_of_mem (show g ∈ Prod.mk τ ⁻¹' E from h)]
      rfl
    · rw [indicator_of_notMem h,indicator_of_notMem (show g ∉ Prod.mk τ ⁻¹' E from h)]

theorem section_monotone_carrier_moment {T : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] {M : ℕ} (π : PMF T) (E : Set (T × Vec M))
    (hE : MeasurableSet E)
    (hMove : ∀ (i j : Fin M), i < j → ∀ p ∈ E, ∀ u : ℝ, 0 ≤ u →
      (p.1,p.2+u • (EuclideanSpace.single j 1-EuclideanSpace.single i 1)) ∈ E)
    (hConst : ∀ p ∈ E, ∀ u : ℝ, (p.1,p.2+u • (WithLp.toLp 2 fun _ => (1:ℝ))) ∈ E) :
    let m := ∫ x in E, x.2 ∂π.toMeasure.prod (stdGaussian (Vec M))
    Monotone m.ofLp ∧ (∑ j, m j) = 0 := by
  intro m
  let A (τ : T) := Prod.mk τ ⁻¹' E
  let f (τ : T) := ∫ g in A τ, g ∂stdGaussian (Vec M)
  let e : Vec M := WithLp.toLp 2 (fun _ => 1)
  have hA (τ : T) : MeasurableSet (A τ) := hE.preimage (measurable_const.prodMk measurable_id)
  have hm : m = ∑ τ, (π τ).toReal • f τ := section_fiber_moment π E hE
  have hf (τ : T) : Monotone (f τ).ofLp :=
    gaussian_moment_monotone (A τ) (hA τ) (fun i j hij g hg u hu => hMove i j hij (τ,g) hg u hu)
  have hC (τ : T) : ⟪e,f τ⟫ = 0 := by
    have hPlus := gaussian_moment_inner_nonneg (A τ) (hA τ) e (fun g hg u _ => hConst (τ,g) hg u)
    have hMinus := gaussian_moment_inner_nonneg (A τ) (hA τ) (-e) (fun g hg u _ => by
      rw [smul_neg,← neg_smul]
      exact hConst (τ,g) hg (-u))
    change 0 ≤ ⟪-e,f τ⟫ at hMinus
    rw [inner_neg_left] at hMinus
    exact le_antisymm (neg_nonneg.mp hMinus) hPlus
  constructor
  · intro i j hij
    change m i ≤ m j
    rw [hm]
    let L (k : Fin M) := EuclideanSpace.proj (𝕜 := ℝ) k
    change L i (∑ τ, (π τ).toReal • f τ) ≤ L j (∑ τ, (π τ).toReal • f τ)
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hf τ hij) ENNReal.toReal_nonneg
  · have hEm : ⟪e,m⟫ = ∑ j, m j := by
      rw [PiLp.inner_apply]
      simp only [e,WithLp.ofLp_toLp,RCLike.inner_apply',conj_trivial,one_mul]
    rw [← hEm,hm,inner_sum]
    simp only [real_inner_smul_right,hC,mul_zero,Finset.sum_const_zero]

set_option maxHeartbeats 1050000 in
theorem section_fit_monotone_normal {T : ℕ → Type*} [∀ i, Fintype (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, DiscreteMeasurableSpace (T i)] {M : ℕ → ℕ}
    (π : ∀ i, PMF (T i)) (z : ∀ i, T i → ℝ) (v : ∀ i, Vec (M i))
    (E A : ∀ i, Set (T i × Vec (M i))) (V : ∀ i, Submodule ℝ (Vec (M i)))
    (hE : ∀ i, MeasurableSet (E i)) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hMove : ∀ i (j k : Fin (M i)), j < k → ∀ p ∈ E i, ∀ u : ℝ, 0 ≤ u →
      (p.1,p.2+u • (EuclideanSpace.single k 1-EuclideanSpace.single j 1)) ∈ E i)
    (hConst : ∀ i p, p ∈ E i → ∀ u : ℝ,
      (p.1,p.2+u • (WithLp.toLp 2 fun _ => (1:ℝ))) ∈ E i)
    (hAE : ∀ i w, w ∈ V i → ‖w‖ ≤ 1 → ∀ p ∈ A i, (p.1,p.2+w) ∈ E i)
    (hCDF : ∀ a, Tendsto (fun i => ((π i).toMeasure.prod (stdGaussian (Vec (M i)))).real
      (sectionTestSet (z i) (v i) a)) atTop (𝓝 (cdf (gaussianReal 0 1) a)))
    (hT : Tendsto (fun i => ((π i).toMeasure.prod (stdGaussian (Vec (M i)))).real
      (E i ∆ sectionTestSet (z i) (v i) 0)) atTop (𝓝 0))
    (hA : Tendsto (fun i => ((π i).toMeasure.prod (stdGaussian (Vec (M i)))).real
      (A i ∆ sectionTestSet (z i) (v i) 0)) atTop (𝓝 0)) :
    ∃ u : ∀ i, Vec (M i), (∀ i, Antitone (u i).ofLp ∧ (∑ j, u i j) = 0) ∧
      Tendsto (fun i => ‖u i-v i‖) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖(V i).starProjection (u i)‖) atTop (𝓝 0) := by
  let Q (i : ℕ) := (π i).toMeasure.prod (stdGaussian (Vec (M i)))
  let T₀ (i : ℕ) := sectionTestSet (z i) (v i) 0
  let m (i : ℕ) := ∫ x in E i, x.2 ∂Q i
  let m₀ (i : ℕ) := ∫ x in T₀ i, x.2 ∂Q i
  let d := gaussianPDFReal 0 1 0
  have hd : 0 < d := gaussianPDFReal_pos _ _ _ one_ne_zero
  let u (i : ℕ) := (-d⁻¹) • m i
  have hM : Tendsto (fun i => ‖m i-m₀ i‖) atTop (𝓝 0) := by
    have hlim := hT.sqrt
    rw [Real.sqrt_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
    exact gaussian_moment_symmDiff (Q i) Prod.snd measurePreserving_snd (E i) (T₀ i) (hE i)
      (sectionTestSet_measurable (z i) Measurable.of_discrete (v i) 0)
  have hM₀ := section_test_moment_limit π z v hv hCDF
  have hu : Tendsto (fun i => ‖u i-v i‖) atTop (𝓝 0) := by
    have hlim := ((hM.add hM₀).const_mul d⁻¹)
    rw [add_zero,mul_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
    have hU : u i-v i = (-d⁻¹) • (m i+d • v i) := by
      unfold u
      rw [smul_add,smul_smul,neg_mul,inv_mul_cancel₀ hd.ne',neg_one_smul,sub_eq_add_neg]
    rw [hU,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (inv_nonneg.mpr hd.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
    change ‖m i+d • v i‖ ≤ ‖m i-m₀ i‖+‖m₀ i+d • v i‖
    have h := norm_add_le (m i-m₀ i) (m₀ i+d • v i)
    rw [← add_assoc,sub_add_cancel] at h
    exact h
  have hV : Tendsto (fun i => ‖(V i).starProjection (v i)‖) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun b hb => Eventually.of_forall (fun _ => hb.trans_le (norm_nonneg _)),?_⟩
    intro b hb
    have hlim := hA.add (hT.sqrt.const_mul (Real.exp (1/2)))
    rw [Real.sqrt_zero,mul_zero,add_zero] at hlim
    have hlim' := (hCDF 0).sub (hCDF (-b))
    have hPos : 0 < cdf (gaussianReal 0 1) 0-cdf (gaussianReal 0 1) (-b) :=
      sub_pos.mpr (g4_gaussian_cdf_strictMono (neg_lt_zero.mpr hb))
    have hP := hlim'.sub hlim
    rw [sub_zero] at hP
    filter_upwards [hP.eventually (lt_mem_nhds hPos)] with i hi
    have he := section_end_projection_inequality (π i).toMeasure (z i) Measurable.of_discrete
      (A i) (E i) (hE i) (v i) (V i) (hAE i)
    change (Q i).real (T₀ i)-(Q i).real (sectionTestSet (z i) (v i) (-‖(V i).starProjection (v i)‖)) ≤ _ at he
    by_contra hge
    have hsub : sectionTestSet (z i) (v i) (-‖(V i).starProjection (v i)‖) ⊆
        sectionTestSet (z i) (v i) (-b) := fun _ hx =>
      (show _ ≤ _ from hx).trans (neg_le_neg (le_of_not_gt hge))
    have hle := measureReal_mono (μ := Q i) hsub
    linarith only [he,hi,hle]
  refine ⟨u,?_,hu,?_⟩
  · intro i
    obtain ⟨hU,hS⟩ := section_monotone_carrier_moment (π i) (E i) (hE i) (hMove i) (hConst i)
    refine ⟨fun j k hjk => ?_,?_⟩
    · change (-d⁻¹)*m i k ≤ (-d⁻¹)*m i j
      exact mul_le_mul_of_nonpos_left (hU hjk) (neg_nonpos.mpr (inv_nonneg.mpr hd.le))
    · change (∑ j : Fin (M i), (-d⁻¹)*m i j) = 0
      rw [← Finset.mul_sum,show (∑ j, m i j) = 0 from hS,mul_zero]
  have hlim := hu.add hV
  rw [add_zero] at hlim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hlim
  have he := norm_add_le ((V i).starProjection (u i-v i)) ((V i).starProjection (v i))
  rw [← map_add,sub_add_cancel] at he
  exact he.trans (add_le_add_left (Submodule.norm_starProjection_apply_le _ _) _)

end Diffuse
