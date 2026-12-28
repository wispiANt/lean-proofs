module

public import Chord.CompoundPoissonLaw

@[expose] public section

/-! Exponential moments of the compound Poisson mixture at both signs. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Chord

theorem iidSumLaw_integrable_exponential (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) (hμ : Integrable (fun y => Real.exp (-t*y)) μ) :
    Integrable (fun y => Real.exp (-t*y)) (iidSumLaw n μ) := by
  unfold iidSumLaw
  rw [integrable_map_measure (by fun_prop : Continuous (fun y : ℝ => Real.exp (-t*y))).aestronglyMeasurable
    (measurable_iidSum n).aemeasurable]
  change Integrable (fun y : Fin n → ℝ => Real.exp (-t * ∑ i, y i)) _
  simp only [Finset.mul_sum,Real.exp_sum]
  exact Integrable.fin_nat_prod (f := fun (_ : Fin n) y => Real.exp (-t*y)) (fun _ => hμ)

end Chord
