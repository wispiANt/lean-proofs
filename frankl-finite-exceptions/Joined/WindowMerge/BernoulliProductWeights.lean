module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

namespace WindowMerge

noncomputable section

/-- The finite product of Bernoulli weights gives the expectation in its
independent product measure. -/
theorem bernoulli_product_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Set.Icc (0 : ℝ) 1) (F : (ι → Bool) → ℝ) :
    (∫ b, F b ∂(Measure.pi (fun i => bernoulliMeasure true false (p i)))) =
      ∑ b : ι → Bool, (∏ i, if b i = true then (p i : ℝ) else 1-p i)*F b := by
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (bernoulliMeasure true false (p i)).real {b i} = _
  rw [bernoulliMeasure_real_apply _ (MeasurableSet.singleton _)]
  cases b i <;> simp [unitInterval.symm]

/-- The mean of a sum of coordinate tests equals the sum of their
two-point Bernoulli means. -/
theorem bernoulli_product_mean {ι : Type*} [Fintype ι]
    (p : ι → Set.Icc (0 : ℝ) 1) (f : ι → Bool → ℝ) :
    (∫ b : ι → Bool, ∑ i, f i (b i)
      ∂(Measure.pi (fun i => bernoulliMeasure true false (p i)))) =
      ∑ i, ((p i : ℝ)*f i true + (1-p i)*f i false) := by
  let η (i : ι) := bernoulliMeasure true false (p i)
  change (∫ b : ι → Bool, ∑ i, f i (b i) ∂Measure.pi η) = _
  have hint (i : ι) : Integrable (fun b : ι → Bool => f i (b i)) (Measure.pi η) :=
    Integrable.of_finite
  rw [integral_finsetSum _ fun i _ => hint i]
  apply Finset.sum_congr rfl
  intro i _
  have hpres := measurePreserving_eval η i
  have hf : Measurable (f i) := Measurable.of_discrete
  rw [← integral_map hpres.measurable.aemeasurable hf.aestronglyMeasurable, hpres.map_eq]
  exact integral_bernoulliMeasure true false (p i) (f i)

end
end WindowMerge
