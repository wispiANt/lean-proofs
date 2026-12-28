module

public import Joined.WindowMerge.MeanRectangle

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section

theorem mean_rectangle_data {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (a b c d h δ M : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hh : 2 < h) (hδ : 0 ≤ δ)
    (hA : ∀ x, X x ∈ Icc a b) (hB : ∀ x, Y x ∈ Icc c d)
    (K : ℝ → ℝ → ℝ) (hK : rectBound a b c d K)
    (H : ℝ × ℝ → ℝ)
    (he : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc c d, K t s = H (s,t))
    (hk : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc c d,
      |K t s| ≤ δ*measuredCutoffSpread μ X s*measuredCutoffSpread μ Y t)
    (hM : M = ∫ t in c..d, ∫ s in a..b, K t s) :
    let mx := ∫ x, X x ∂μ
    let my := ∫ x, Y x ∂μ
    let D := (Ioc a b ×ˢ Ioc c d).indicator H
    |M| ≤ δ*(2+4/(h-2))^2*(∫ x, |X x-mx|^h ∂μ)^(1/h)*(∫ y, |Y y-my|^h ∂μ)^(1/h) ∧
    Measurable D ∧
    (∀ z, |D z| ≤ δ*measuredCutoffSpread μ X z.1*measuredCutoffSpread μ Y z.2) ∧
    M = ∫ z, D z ∂(volume.prod volume) := by
  intro mx my D
  let S := Ioc a b ×ˢ Ioc c d
  let F := fun z : ℝ × ℝ => K z.2 z.1
  have hs : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hf : ClipBound S F := ClipBound.comp hK Prod.swap measurable_swap
    (fun _ hz => ⟨Ioc_subset_Icc_self hz.2,Ioc_subset_Icc_self hz.1⟩)
  have heq : D = S.indicator F := by
    ext z
    by_cases hz : z ∈ S
    · rw [show D = S.indicator H by rfl,indicator_of_mem hz,indicator_of_mem hz]
      exact (he _ hz.1 _ hz.2).symm
    change S.indicator H z = _
    rw [indicator_of_notMem hz,indicator_of_notMem hz]
  rw [heq]
  refine ⟨mean_rectangle μ X Y hX hY a b c d h δ M hab hcd hh hδ hA hB K hK hk hM,
    hf.1.indicator hs,?_,?_⟩
  · intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact hk _ hz.1 _ hz.2
    rw [indicator_of_notMem hz,abs_zero]
    unfold measuredCutoffSpread
    positivity
  · have hi : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
      apply hf.integrable
      rw [Measure.prod_restrict]
      exact ae_restrict_mem hs
    rw [integral_indicator hs]
    unfold S
    rw [← Measure.prod_restrict,integral_prod_symm F hi,hM]
    simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,F]

end
end WindowMerge
