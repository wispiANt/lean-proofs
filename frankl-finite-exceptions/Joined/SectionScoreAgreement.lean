module

public import Joined.G4SignAgreement
public import Joined.SectionMonotoneScore

@[expose] public section

/-! A quantitative bridge error and a vanishing Gaussian coefficient
error preserve the sign of the typed test. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace symmDiff
noncomputable section

namespace Diffuse

private theorem section_gaussian_linear_tail {M : ℕ} (v : Vec M) (x : ℝ) (hx : 0 < x) :
    (stdGaussian (Vec M)).real {g | x < |⟪v,g⟫|} ≤ ‖v‖^2/x^2 := by
  let γ := stdGaussian (Vec M)
  let E : Set (Vec M) := {g | x < |⟪v,g⟫|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (innerSL ℝ v).continuous.measurable)
  have hi : Integrable (fun g => ⟪v,g⟫^2) γ :=
    (memLp_two_iff_integrable_sq (innerSL ℝ v).continuous.aestronglyMeasurable).mp
      (PriceNoise.memLp_inner v)
  have h := setIntegral_ge_of_const_le_real (μ := γ) (s := E) (c := x^2)
    hE (measure_ne_top _ _) (fun g hg => by
      change x < |⟪v,g⟫| at hg
      rw [← sq_abs ⟪v,g⟫]
      exact pow_le_pow_left₀ hx.le hg.le _) hi.integrableOn
  have he := h.trans (setIntegral_le_integral (s := E) hi (ae_of_all _ fun _ => sq_nonneg _))
  rw [PriceNoise.integral_inner_sq] at he
  exact (le_div_iff₀ (sq_pos_of_ne_zero hx.ne')).mpr ((mul_comm _ _).le.trans he)

theorem section_score_agreement {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {M : ℕ → ℕ} (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ∀ i, Ω i → Vec (M i)) (hg : ∀ i, Measurable (g i))
    (hG : ∀ i, (μ i).map (g i) = stdGaussian (Vec (M i)))
    (v w : ∀ i, Vec (M i)) (hNorm : Tendsto (fun i => ‖w i-v i‖) atTop (𝓝 0))
    (Z F : ∀ i, Ω i → ℝ) (hTest : ∀ i, Measurable (fun x => Z i x+⟪v i,g i x⟫))
    (hCDF : ∀ a, Tendsto (fun i => (μ i).real {x | Z i x+⟪v i,g i x⟫ ≤ a}) atTop
      (𝓝 (cdf (gaussianReal 0 1) a)))
    (bad : ∀ i, Set (Ω i)) (hBad : Tendsto (fun i => (μ i).real (bad i)) atTop (𝓝 0))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hError : ∀ᶠ i in atTop, ∀ x ∉ bad i, |F i x-(Z i x+⟪w i,g i x⟫)| ≤ e i) :
    Tendsto (fun i => (μ i).real ({x | F i x ≤ 0} ∆ {x | Z i x+⟪v i,g i x⟫ ≤ 0})) atTop (𝓝 0) := by
  let Y (i : ℕ) (x : Ω i) := Z i x+⟪v i,g i x⟫
  let Φ (a : ℝ) := cdf (gaussianReal 0 1) a
  have hΦ : ContinuousAt Φ 0 := by
    letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact cdf_continuousAt_of_null_singletons _ _
  apply tendsto_order.mpr
  refine ⟨fun x hx => Eventually.of_forall (fun _ => hx.trans_le measureReal_nonneg),?_⟩
  intro t ht
  have hLim : Tendsto (fun a : ℝ => Φ a-Φ (-2*a)) (𝓝 0) (𝓝 0) := by
    have hn : Tendsto (fun a : ℝ => -2*a) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq,Pi.mul_apply,mul_zero] using ((continuousAt_id : ContinuousAt (fun x : ℝ => x) 0).tendsto.const_mul (-2:ℝ))
    simpa only [Function.comp_apply,sub_self] using hΦ.tendsto.sub (hΦ.tendsto.comp hn)
  have hla : ∀ᶠ a in 𝓝[>] (0:ℝ), Φ a-Φ (-2*a) < t/4 :=
    eventually_nhdsWithin_of_eventually_nhds (hLim.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨a,hΦa,ha⟩ := (hla.and eventually_mem_nhdsWithin).exists
  have ha' : 0 < a := ha
  have hBand : ∀ᶠ i in atTop, (μ i).real {x | |Y i x| ≤ a} < t/3 := by
    have h := (hCDF a).sub (hCDF (-2*a))
    filter_upwards [h.eventually (gt_mem_nhds (show Φ a-Φ (-2*a) < t/3 by linarith only [hΦa,ht]))] with i hi
    let S := {x | Y i x ≤ a}
    let T := {x | Y i x ≤ -2*a}
    have hS : MeasurableSet S := hTest i measurableSet_Iic
    have hT : MeasurableSet T := hTest i measurableSet_Iic
    have hTS : T ⊆ S := by
      intro x hx
      change Y i x ≤ -2*a at hx
      exact hx.trans (by linarith only [ha'])
    have hSub : {x | |Y i x| ≤ a} ⊆ S \ T := by
      intro x hx
      have hx' := abs_le.mp (show |Y i x| ≤ a from hx)
      refine ⟨hx'.2,?_⟩
      intro hz
      change Y i x ≤ -2*a at hz
      linarith only [hx'.1,hz,ha']
    have hh := measureReal_mono (μ := μ i) hSub
    rw [measureReal_sdiff hTS hT] at hh
    exact hh.trans_lt hi
  have hTail : Tendsto (fun i => ‖w i-v i‖^2/(a/2)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] using (hNorm.pow 2).div_const ((a/2)^2)
  filter_upwards [hError,he.eventually (gt_mem_nhds (by positivity : 0 < a/2)),
    hBad.eventually (gt_mem_nhds (by positivity : 0 < t/3)), hBand,
    hTail.eventually (gt_mem_nhds (by positivity : 0 < t/3))] with i hEi hei hbi hBi hTi
  let A : Set (Vec (M i)) := {x | a/2 < |⟪w i-v i,x⟫|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (innerSL ℝ (w i-v i)).continuous.measurable)
  have hMap : (μ i).real (g i ⁻¹' A) = (stdGaussian (Vec (M i))).real A := by
    rw [← map_measureReal_apply (hg i) hA,hG i]
  have hSub : {x | F i x ≤ 0} ∆ {x | Y i x ≤ 0} ⊆
      bad i ∪ ((g i ⁻¹' A) ∪ {x | |Y i x| ≤ a}) := by
    intro x hx
    by_cases hb : x ∈ bad i
    · exact Or.inl hb
    by_cases hA : g i x ∈ A
    · exact Or.inr (Or.inl hA)
    right
    right
    have e₁ := abs_le.mp (hEi x hb)
    have e₂ : |⟪w i,g i x⟫-⟪v i,g i x⟫| ≤ a/2 := by
      rw [← inner_sub_left]
      exact le_of_not_gt hA
    have e₃ := abs_le.mp e₂
    change |Z i x+⟪v i,g i x⟫| ≤ a
    apply abs_le.mpr
    rcases Set.mem_symmDiff.mp hx with ⟨hf,hg⟩|⟨hg,hf⟩
    · change F i x ≤ 0 at hf
      change ¬Z i x+⟪v i,g i x⟫ ≤ 0 at hg
      exact ⟨by linarith only [lt_of_not_ge hg,ha'],by linarith only [hf,e₁.1,e₃.1,hei]⟩
    · change Z i x+⟪v i,g i x⟫ ≤ 0 at hg
      change ¬F i x ≤ 0 at hf
      exact ⟨by linarith only [lt_of_not_ge hf,e₁.2,e₃.2,hei],by linarith only [hg,ha']⟩
  have hh := (measureReal_mono (μ := μ i) hSub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  have hA' := (section_gaussian_linear_tail (w i-v i) (a/2) (by positivity)).trans_lt hTi
  change (stdGaussian (Vec (M i))).real A < t/3 at hA'
  rw [hMap] at hh
  linarith only [hh,hA',hbi,hBi]

end Diffuse
