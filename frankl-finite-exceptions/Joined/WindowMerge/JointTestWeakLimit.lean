module

public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.WindowMerge.CoupledLawTranslation

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace WindowMerge

noncomputable section

/-- A bounded product test can be evaluated against the joint weak
limit, even when the observations are coupled perturbations on
different sampling spaces. -/
theorem coupled_product_test_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (X Y : ∀ n, Ω n → ℝ × ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (ν₁ ν₂ : ProbabilityMeasure ℝ) (f g : ℝ →ᵇ ℝ)
    (hd : ∀ δ : ENNReal, 0 < δ →
      Tendsto (fun n => (μ n : Measure (Ω n)) {x | δ ≤ edist (X n x) (Y n x)}) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (μ n).map (Y n)) atTop
      (𝓝 (⟨(ν₁ : Measure ℝ).prod (ν₂ : Measure ℝ),inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)))) :
    Tendsto (fun n => ∫ x, f (X n x).1*g (X n x).2 ∂(μ n : Measure (Ω n))) atTop
      (𝓝 ((∫ x, f x ∂(ν₁ : Measure ℝ))*(∫ y, g y ∂(ν₂ : Measure ℝ)))) := by
  let ν : ProbabilityMeasure (ℝ × ℝ) := ⟨(ν₁ : Measure ℝ).prod (ν₂ : Measure ℝ),inferInstance⟩
  let H : (ℝ × ℝ) →ᵇ ℝ :=
    f.compContinuous ⟨Prod.fst,continuous_fst⟩ * g.compContinuous ⟨Prod.snd,continuous_snd⟩
  have h := weak_limit_of_coupled_displacements μ X Y hX hY ν hd hlim
  have hh := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) H
  have hmap (n : ℕ) :
      (∫ y, H y ∂((μ n).map (X n) : Measure (ℝ × ℝ))) =
      ∫ x, f (X n x).1*g (X n x).2 ∂(μ n : Measure (Ω n)) :=
    integral_map (hX n).aemeasurable H.continuous.measurable.aestronglyMeasurable
  have he : (∫ y, H y ∂(ν : Measure (ℝ × ℝ))) =
      (∫ x, f x ∂(ν₁ : Measure ℝ))*(∫ y, g y ∂(ν₂ : Measure ℝ)) :=
    integral_prod_mul f g
  simpa only [hmap,he] using hh

end
end WindowMerge
