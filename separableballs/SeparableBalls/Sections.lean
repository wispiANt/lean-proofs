module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory MeasureTheory.Measure Metric Set Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal
theorem sections {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X × Y → E}
    (hf : MeasurePreserving f (μ.prod ν) volume) {K : Set E} (hK : IsCompact K) :
    Integrable (fun x => ν.real {y | f (x,y) ∈ K}) μ ∧
    (∫ x, ν.real {y | f (x,y) ∈ K} ∂μ) = volume.real K := by
  have hm := hK.measurableSet.preimage hf.measurable
  have he := hf.measure_preimage hK.measurableSet.nullMeasurableSet
  have ht : μ.prod ν (f ⁻¹' K) ≠ ∞ := by rw [he]; exact hK.measure_lt_top.ne
  refine ⟨integrable_measure_prodMk_left hm ht, ?_⟩
  change (∫ x, (ν (Prod.mk x ⁻¹' (f ⁻¹' K))).toReal ∂μ) = (volume K).toReal
  rw [integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
    (ae_measure_lt_top hm ht), ← prod_apply hm, he]

end SeparableBalls
