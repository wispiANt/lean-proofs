module

public import Chord.FiniteVariation

@[expose] public section

/-! Separate one coordinate from the iid sum in a cutoff integral,
allowing different weights for that coordinate and the remaining sum. -/

open MeasureTheory

namespace Chord

theorem integral_split_iid_cutoff {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ) (i : Fin (n+1)) (f g : ℝ → ℝ)
    (hf : Integrable f μ) (hg : Measurable g)
    (hgi : Integrable g (iidSumLaw n μ)) :
    (∫ y in {y : Fin (n+1) → ℝ | ∑ j, y j ≤ b},
      f (y i) * g (∑ j : Fin n, y (i.succAbove j))
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
    ∫ z, f z * (∫ t in Set.Iic (b-z), g t ∂iidSumLaw n μ) ∂μ := by
  let P := Measure.pi (fun _ : Fin (n+1) => μ)
  let Q := Measure.pi (fun _ : Fin n => μ)
  let S (y : Fin n → ℝ) := ∑ j, y j
  let A := {y : Fin (n+1) → ℝ | ∑ j, y j ≤ b}
  let B := {p : ℝ × (Fin n → ℝ) | p.1 + S p.2 ≤ b}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let φ := B.indicator (fun p => f p.1 * g (S p.2))
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum _) measurable_const
  have hB : MeasurableSet B := by
    exact measurableSet_le (measurable_fst.add ((measurable_iidSum n).comp measurable_snd))
      measurable_const
  have he : MeasurePreserving e P (μ.prod Q) := measurePreserving_piFinSuccAbove _ i
  have hpre (y : Fin (n+1) → ℝ) : e y ∈ B ↔ y ∈ A := by
    change _ + ∑ j : Fin n, y (i.succAbove j) ≤ b ↔ _
    exact (congrArg (· ≤ b) (Fin.sum_univ_succAbove y i).symm).to_iff
  have hcomp : A.indicator (fun y => f (y i) * g (∑ j : Fin n, y (i.succAbove j))) =
      φ ∘ e := by
    funext y
    change A.indicator (fun y => f (y i) * g (∑ j : Fin n, y (i.succAbove j))) y =
      B.indicator (fun p => f p.1 * g (S p.2)) (e y)
    by_cases h : y ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hpre y).2 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem ((hpre y).not.mpr h)]
  have hG : Integrable (fun y => g (S y)) Q :=
    hgi.comp_aemeasurable (measurable_iidSum n).aemeasurable
  change (∫ y in A, _ ∂P) = _
  rw [← integral_indicator hA, hcomp]
  change (∫ y, φ (e y) ∂P) = _
  rw [he.integral_comp' φ, integral_prod φ ((hf.mul_prod hG).indicator hB)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change (∫ y, φ (z,y) ∂Q) = _
  let C := S ⁻¹' Set.Iic (b-z)
  have hC : MeasurableSet C := measurable_iidSum n measurableSet_Iic
  have hφ (y : Fin n → ℝ) : φ (z,y) = C.indicator (fun y => f z*g (S y)) y := by
    change B.indicator _ (z,y) = _
    have hc : (z,y) ∈ B ↔ y ∈ C := by
      change z+S y ≤ b ↔ S y ≤ b-z
      rw [le_sub_iff_add_le, add_comm z]
    by_cases h : y ∈ C
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hc.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (hc.not.mpr h)]
  simp_rw [hφ]
  rw [integral_indicator hC, integral_const_mul, iidSumLaw,
    setIntegral_map (f := g) measurableSet_Iic hg.aestronglyMeasurable
      (measurable_iidSum n).aemeasurable]

end Chord
