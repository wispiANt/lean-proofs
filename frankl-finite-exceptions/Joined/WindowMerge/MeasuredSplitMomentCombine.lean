module

public import Joined.WindowMerge.MeasuredSplitVariance

@[expose] public section

open MeasureTheory

namespace WindowMerge

noncomputable section

/-- In the continuous split law the raw quadratic comparison with the
independent centered sum gives the variance bound with the same losses. -/
theorem measured_split_variance_from_raw {Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω) (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (S : Ω → ℝ) (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ) (m α ε : ℝ)
    (hS : Integrable S μ) (hS₂ : Integrable (fun x => (S x)^2) μ)
    (hX : Integrable X ν₁) (hY : Integrable Y ν₂)
    (hX₂ : Integrable (fun x => (X x)^2) ν₁) (hY₂ : Integrable (fun y => (Y y)^2) ν₂)
    (hcX : (∫ x, X x ∂ν₁) = 0) (hcY : (∫ y, Y y ∂ν₂) = 0) :
    let V := (∫ x, (X x)^2 ∂ν₁)+(∫ y, (Y y)^2 ∂ν₂)
    (∫ x, (S x-m)^2 ∂μ) ≤ (∫ q, (X q.1+Y q.2)^2 ∂ν₁.prod ν₂)+α*V+ε →
    (∫ x, (S x-(∫ y, S y ∂μ))^2 ∂μ) ≤ (1+α)*V+ε := by
  intro V hraw
  refine (measured_variance_le_raw μ S hS hS₂ m).trans ?_
  rw [measured_independent_split_second ν₁ ν₂ X Y hX hY hX₂ hY₂ hcX hcY] at hraw
  change (∫ x, (S x-m)^2 ∂μ) ≤ V+α*V+ε at hraw
  exact hraw.trans_eq (by ring)

end
end WindowMerge
