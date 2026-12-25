module

public import Shen.Structure.Interface

@[expose] public section
namespace BrualdiShen.Crossing

/-- Conditional composition. The module Crossing supplies all four hypotheses. -/
theorem crossing_of_parts (cells : CellsExist) (weights : WeightsExist)
    (rounding : RoundingExists) (correction : CorrectionExists) : CrossingTheorem := by
  obtain ⟨M₁,h₁⟩ := cells
  obtain ⟨M₂,h₂⟩ := weights
  obtain ⟨M₃,h₃⟩ := rounding
  obtain ⟨M₄,h₄⟩ := correction
  refine ⟨max (max M₁ M₂) (max M₃ M₄),?_⟩
  intro r c hr hc er ec hM hrc hcr A ha hd
  obtain ⟨hM,hM'⟩ := max_le_iff.mp hM
  obtain ⟨a,b⟩ := max_le_iff.mp hM
  obtain ⟨e,f⟩ := max_le_iff.mp hM'
  obtain ⟨C⟩ := h₁ hr hc er ec a hrc hcr A ha hd.le
  obtain ⟨w⟩ := h₂ hr hc er ec b hrc hcr A ha hd.le C
  obtain ⟨P,hP⟩ := h₃ hr hc er ec e hrc hcr A ha hd.le C w
  exact h₄ hr hc er ec f hrc hcr A ha hd.le C P hP

end BrualdiShen.Crossing
