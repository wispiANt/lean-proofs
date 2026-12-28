module

public import Chord.IndependentQuota

@[expose] public section

/-! Remove a deterministic coordinate and shift the quota by its value
in the independent range-compression induction. -/

open MeasureTheory

namespace Chord

theorem independentLowerTail_remove_constant {n : ℕ} {m : Fin (n+1) → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (i : Fin (n+1)) {w b : ℝ}
    (hi : ∀ᵐ y ∂(μ i).measure, y = w) :
    independentLowerTail μ b =
      independentLowerTail (fun j => μ (i.succAbove j)) (b-w) := by
  let P := Measure.pi (fun i => (μ i).measure)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let Q := Measure.pi (fun j => (μ (i.succAbove j)).measure)
  let S := {z : Fin n → ℝ | ∑ j, z j ≤ b-w}
  have hS : MeasurableSet S := measurableSet_le (measurable_iidSum n) measurable_const
  have hE : MeasurePreserving E P ((μ i).measure.prod Q) := measurePreserving_piFinSuccAbove _ i
  have hmeas : MeasurePreserving Prod.snd ((μ i).measure.prod Q) Q :=
    measurePreserving_snd
  have hI : ∀ᵐ y ∂P, y i = w :=
    (measurePreserving_eval (fun j => (μ j).measure) i).quasiMeasurePreserving.ae hi
  have he : {y : Fin (n+1) → ℝ | ∑ j, y j ≤ b} =ᵐ[P] (Prod.snd ∘ E) ⁻¹' S := by
    filter_upwards [hI] with y hy
    change (∑ j, y j) ≤ b ↔ (∑ j : Fin n, y (i.succAbove j)) ≤ b-w
    rw [Fin.sum_univ_succAbove y i,hy]
    constructor <;> intro h <;> linarith only [h]
  change P.real _ = Q.real S
  rw [Measure.real,measure_congr he,← Measure.real,
    ← map_measureReal_apply (hmeas.comp hE).measurable hS,(hmeas.comp hE).map_eq]

theorem deficit_remove_constant {c w M b : ℝ} (hc : 1 ≤ c) (hw : 0 ≤ w) :
    M-c*b ≤ (M-w)-c*(b-w) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hw]

end Chord
