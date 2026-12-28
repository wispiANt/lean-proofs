module

public import Joined.G4Agreement
public import Joined.PriceNoiseKernel

@[expose] public section

/-! Stability of the coupled sign decision under a vanishing
Gaussian vector error and a vanishing deterministic bridge error. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

private theorem gaussian_linear_tail {M : ℕ} (v : Vec M) (x : ℝ) (hx : 0 < x) :
    (stdGaussian (Vec M)).real {g | x < |⟪v,g⟫|} ≤ ‖v‖^2/x^2 := by
  let γ := stdGaussian (Vec M)
  let E : Set (Vec M) := {g | x < |⟪v,g⟫|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (innerSL ℝ v).continuous.measurable)
  have hi : Integrable (fun g => ⟪v,g⟫^2) γ := by
    apply (memLp_two_iff_integrable_sq (innerSL ℝ v).continuous.aestronglyMeasurable).mp
    exact PriceNoise.memLp_inner v
  have h := setIntegral_ge_of_const_le_real (μ := γ) (s := E) (c := x^2)
    hE (measure_ne_top _ _) (fun g hg => by
      change x < |⟪v,g⟫| at hg
      rw [← sq_abs ⟪v,g⟫]
      exact pow_le_pow_left₀ hx.le hg.le _) hi.integrableOn
  have he := (h.trans (setIntegral_le_integral (s := E) hi (ae_of_all _ fun _ => sq_nonneg _)))
  rw [PriceNoise.integral_inner_sq] at he
  exact (le_div_iff₀ (sq_pos_of_ne_zero hx.ne')).mpr ((mul_comm _ _).le.trans he)

private theorem gaussian_band_small (ε : ℝ) (hε : 0 < ε) :
    ∃ a > 0, (gaussianReal 0 1).real (Icc (-a) a) < ε := by
  let γ := gaussianReal 0 1
  have hnc : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  let F := cdf γ
  have hc := cdf_continuousAt_of_null_singletons γ 0
  have hl : Tendsto (fun x : ℝ => F x-F (-2*x)) (𝓝 0) (𝓝 0) := by
    have hz : Tendsto (fun x : ℝ => -2*x) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq,mul_zero] using (continuousAt_id : ContinuousAt (fun x : ℝ => x) 0).tendsto.const_mul (-2)
    have hh := hc.tendsto.sub (hc.tendsto.comp hz)
    simpa only [F,sub_self,Function.comp_apply] using hh
  have he := hl.eventually (gt_mem_nhds hε)
  obtain ⟨_,a,ha,hea⟩ := (mem_nhds_iff_exists_Ioo_subset (α := ℝ)).mp he
  obtain ⟨b,hb,hb'⟩ := exists_between ha.2
  refine ⟨b,hb,lt_of_le_of_lt ?_ (hea ⟨ha.1.trans hb,hb'⟩)⟩
  have hsub : Icc (-b) b ⊆ Ioc (-2*b) b := fun z hz => ⟨by linarith [hz.1],hz.2⟩
  refine (measureReal_mono hsub).trans_eq ?_
  change γ.real (Ioc (-2*b) b) = (F b:ℝ)-F (-2*b)
  dsimp only [F]
  rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
    cdf_eq_real,cdf_eq_real]

theorem g4_sign_agreement {M : ℕ → ℕ} {R : ℕ → Type*} [∀ i, MeasurableSpace (R i)]
    (μ : (i : ℕ) → Measure (R i × Vec (M i)))
    (hμ : ∀ᶠ i in atTop, (μ i).map Prod.snd = stdGaussian (Vec (M i)))
    (v w : (i : ℕ) → Vec (M i))
    (hv : ∀ᶠ i in atTop, ‖v i‖ = 1)
    (hw : Tendsto (fun i => ‖w i-v i‖) atTop (𝓝 0))
    (F : (i : ℕ) → R i → ℝ) (bad : (i : ℕ) → Set (R i × Vec (M i)))
    (hBad : Tendsto (fun i => (μ i).real (bad i)) atTop (𝓝 0))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ᶠ i in atTop, ∀ z ∉ bad i, |F i z.1-⟪w i,z.2⟫| ≤ e i) :
    Tendsto (fun i => (μ i).real
      ((Prod.fst ⁻¹' {x | 0 ≤ F i x}) ∆ (Prod.snd ⁻¹' g4Halfspace (v i) 0))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun t ht => Eventually.of_forall (fun _ => ht.trans_le measureReal_nonneg),?_⟩
  intro t ht
  obtain ⟨a,ha,hBand⟩ := gaussian_band_small (t/3) (by linarith)
  have htail : Tendsto (fun i => ‖w i-v i‖^2/(a/2)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] using (hw.pow 2).div_const ((a/2)^2)
  filter_upwards [hμ,hv,herr,he.eventually (gt_mem_nhds (by linarith : 0 < a/2)),
    hBad.eventually (gt_mem_nhds (by linarith : 0 < t/3)),
    htail.eventually (gt_mem_nhds (by linarith : 0 < t/3))] with i hμi hvi hei hEi hBi hTi
  letI : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp (hμi ▸ inferInstance)
  let T : Set (Vec (M i)) := {g | a/2 < |⟪w i-v i,g⟫|}
  let S : Set (Vec (M i)) := {g | ⟪v i,g⟫ ∈ Icc (-a) a}
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (innerSL ℝ (w i-v i)).continuous.measurable)
  have hS : MeasurableSet S := (innerSL ℝ (v i)).continuous.measurable measurableSet_Icc
  have hmap (A : Set (Vec (M i))) (hA : MeasurableSet A) :
      (μ i).real (Prod.snd ⁻¹' A) = (stdGaussian (Vec (M i))).real A := by
    rw [measureReal_def,← Measure.map_apply measurable_snd hA,hμi]
    rfl
  have hs : (μ i).real (Prod.snd ⁻¹' S) < t/3 := by
    have hp := bridgeDirection_gaussian (v i) hvi
    have hm : (gaussianReal 0 1).real (Icc (-a) a) = (stdGaussian (Vec (M i))).real S := by
      rw [measureReal_def,← hp.map_eq,Measure.map_apply hp.measurable measurableSet_Icc]
      rfl
    rwa [hmap S hS,← hm]
  have hsub : (Prod.fst ⁻¹' {x | 0 ≤ F i x}) ∆ (Prod.snd ⁻¹' g4Halfspace (v i) 0) ⊆
      bad i ∪ ((Prod.snd ⁻¹' T) ∪ (Prod.snd ⁻¹' S)) := by
    intro z hz
    by_cases hb : z ∈ bad i
    · exact Or.inl hb
    by_cases ht : z.2 ∈ T
    · exact Or.inr (Or.inl ht)
    right
    right
    have he₁ := (abs_le.mp (hei z hb))
    have he₂ : |⟪w i,z.2⟫-⟪v i,z.2⟫| ≤ a/2 := by
      rw [← inner_sub_left]
      exact le_of_not_gt ht
    have he₃ := abs_le.mp he₂
    change ⟪v i,z.2⟫ ∈ Icc (-a) a
    rcases Set.mem_symmDiff.mp hz with ⟨hf,hg⟩|⟨hg,hf⟩
    · change 0 ≤ F i z.1 at hf
      change ¬0 < ⟪v i,z.2⟫ at hg
      exact ⟨by linarith only [hf,he₁.2,he₃.2,hEi],by linarith only [le_of_not_gt hg,ha]⟩
    · change ¬0 ≤ F i z.1 at hf
      change 0 < ⟪v i,z.2⟫ at hg
      exact ⟨by linarith only [hg,ha],by linarith only [lt_of_not_ge hf,he₁.1,he₃.1,hEi]⟩
  have hμT := lt_of_le_of_lt ((hmap T hT).trans_le (gaussian_linear_tail _ _ (by linarith : 0 < a/2))) hTi
  have h := (measureReal_mono (μ := μ i) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  linarith only [h,hBi,hμT,hs]

end Diffuse
