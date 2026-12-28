module

public import Chord.PoissonIntensityMove

@[expose] public section

/-! Cutoff probabilities under convolution are averages of shifted cutoffs. -/

open MeasureTheory Set
open scoped MeasureTheory ENNReal

namespace Chord

noncomputable def shiftedCutoff (P : Measure ℝ) (b w : ℝ) : ℝ :=
  P.real (Iic (b-w))

theorem measurable_shiftedCutoff (P : Measure ℝ) [IsFiniteMeasure P] (b : ℝ) :
    Measurable (shiftedCutoff P b) := by
  apply Antitone.measurable
  intro x y hxy
  exact measureReal_mono (Iic_subset_Iic.mpr (sub_le_sub_left hxy b))

theorem shiftedCutoff_mem_Icc (P : Measure ℝ) [IsProbabilityMeasure P] (b w : ℝ) :
    shiftedCutoff P b w ∈ Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg,?_⟩
  calc
    P.real (Iic (b-w)) ≤ P.real univ := measureReal_mono (subset_univ _)
    _ = 1 := by simp

theorem integrable_shiftedCutoff (P η : Measure ℝ) [IsProbabilityMeasure P] [IsFiniteMeasure η]
    (b : ℝ) : Integrable (shiftedCutoff P b) η :=
  (integrable_const (1 : ℝ)).mono_nonneg (measurable_shiftedCutoff P b).aestronglyMeasurable
    (ae_of_all _ fun w => (shiftedCutoff_mem_Icc P b w).1)
    (ae_of_all _ fun w => (shiftedCutoff_mem_Icc P b w).2)

theorem conv_cutoff_eq_integral_shift (P η : Measure ℝ) [IsProbabilityMeasure P] [IsFiniteMeasure η]
    (b : ℝ) : (P ∗ η).real (Iic b) = ∫ w, shiftedCutoff P b w ∂η := by
  let A := {z : ℝ × ℝ | z.1+z.2 ≤ b}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hI : Integrable (A.indicator (fun _ => (1 : ℝ))) (η.prod P) :=
    (integrable_const _).indicator hA
  rw [Measure.conv_comm P η]
  change ((η.prod P).map (fun z : ℝ × ℝ => z.1+z.2)).real (Iic b) = _
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  change (η.prod P).real A = _
  rw [show (η.prod P).real A = (η.prod P).real A • (1 : ℝ) by simp,
    ← setIntegral_const,← integral_indicator hA,
    integral_prod _ hI]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  have hEq : (fun x : ℝ => A.indicator (fun _ => (1 : ℝ)) (w,x)) =
      (Iic (b-w)).indicator (fun _ => (1 : ℝ)) := by
    ext x
    have hmem : (w,x) ∈ A ↔ x ∈ Iic (b-w) := by
      change w+x ≤ b ↔ x ≤ b-w
      constructor <;> intro h <;> linarith
    by_cases hx : x ∈ Iic (b-w) <;> simp [hx,hmem]
  change (∫ x, A.indicator (fun _ => (1 : ℝ)) (w,x) ∂P) = _
  rw [hEq,integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem conv_dirac_cutoff_eq_shift (P : Measure ℝ) [IsProbabilityMeasure P] (b w : ℝ) :
    (P ∗ Measure.dirac w).real (Iic b) = shiftedCutoff P b w := by
  rw [conv_cutoff_eq_integral_shift,integral_dirac]

theorem mass_mul_normalized_conv_cutoff (P η : Measure ℝ) [IsProbabilityMeasure P]
    [IsFiniteMeasure η] (hη : η ≠ 0) (b : ℝ) :
    η.real univ*((P ∗ normalizedMarks η).real (Iic b)-P.real (Iic b)) =
      ∫ w, shiftedCutoff P b w-P.real (Iic b) ∂η := by
  let := normalizedMarks_isProbability η hη
  rw [conv_cutoff_eq_integral_shift,normalizedMarks,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_inv,← measureReal_def,
    integral_sub (integrable_shiftedCutoff P η b) (integrable_const _),
    integral_const,smul_eq_mul]
  have hmass : η.real univ ≠ 0 := by
    exact (ENNReal.toReal_pos (fun hz => hη (Measure.measure_univ_eq_zero.mp hz))
      (measure_ne_top _ _)).ne'
  field_simp

end Chord
