module

public import Chord.RoundingSum

@[expose] public section

/-! Centering before or after rounding gives the same integral
on an event determined only by the unrounded vector. -/

open MeasureTheory
open scoped unitInterval

namespace Chord

theorem roundedSum_centered_at_unrounded_event {d : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A) (x : ℝ) :
    (∫ y in {y : Fin d → ℝ × I | (fun i => (y i).1) ∈ A}, x - roundedSum y
        ∂roundingMeasure d μ) =
      ∫ y in A, x - ∑ i, y i ∂Measure.pi (fun _ : Fin d => μ) := by
  let Q := Measure.pi (fun _ : Fin d => μ)
  let U := Measure.pi (fun _ : Fin d => (volume : Measure I))
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ I (Fin d)
  have he : MeasurePreserving e (roundingMeasure d μ) (Q.prod U) :=
    measurePreserving_arrowProdEquivProdArrow ℝ I (Fin d) _ _
  let B : Set ((Fin d → ℝ) × (Fin d → I)) := Prod.fst ⁻¹' A
  have hB : MeasurableSet B := measurable_fst hA
  let r (p : (Fin d → ℝ) × (Fin d → I)) := ∑ i, roundOne (p.1 i) (p.2 i)
  have hri (p : (Fin d → ℝ) × (Fin d → I)) : 0 ≤ r p ∧ r p ≤ d := by
    have hi (i : Fin d) : 0 ≤ roundOne (p.1 i) (p.2 i) ∧ roundOne (p.1 i) (p.2 i) ≤ 1 := by
      rcases roundOne_mem (p.1 i) (p.2 i) with h | h
      · change roundOne (p.1 i) (p.2 i) = 0 at h
        simp [h]
      · change roundOne (p.1 i) (p.2 i) = 1 at h
        simp [h]
    refine ⟨Finset.sum_nonneg (fun i _ => (hi i).1), ?_⟩
    calc
      r p ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hi i).2
      _ = d := by simp
  have hr : Measurable r := by
    apply Finset.measurable_sum
    intro i _
    have hmeas₁ : Measurable (fun p : (Fin d → ℝ) × (Fin d → I) => p.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have hmeas₂ : Measurable (fun p : (Fin d → ℝ) × (Fin d → I) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact measurable_roundOne.comp (hmeas₁.prodMk hmeas₂)
  have hI : Integrable (fun p => x - r p) (Q.prod U) := by
    apply (integrable_const (|x| + (d : ℝ))).mono' (measurable_const.sub hr).aestronglyMeasurable
    apply ae_of_all
    intro p
    change ‖x-r p‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (abs_sub x (r p)).trans (by
      rw [abs_of_nonneg (hri p).1]
      exact add_le_add le_rfl (hri p).2)
  have hcomp (y : Fin d → ℝ × I) :
      (e ⁻¹' B).indicator (fun ω => x-roundedSum ω) y =
        B.indicator (fun p => x-r p) (e y) := by
    by_cases hy : e y ∈ B
    · rw [Set.indicator_of_mem (show y ∈ e ⁻¹' B from hy), Set.indicator_of_mem hy]
      rfl
    · rw [Set.indicator_of_notMem (show y ∉ e ⁻¹' B from hy), Set.indicator_of_notMem hy]
  change (∫ y in e ⁻¹' B, x - roundedSum y ∂roundingMeasure d μ) = _
  rw [← integral_indicator (he.measurable hB)]
  simp_rw [hcomp]
  rw [he.integral_comp', integral_prod _ (hI.indicator hB), ← integral_indicator hA]
  apply integral_congr_ae
  have hcoord (i : Fin d) : ∀ᵐ y ∂Q, y i ∈ Set.Icc (0 : ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin d => μ) i).quasiMeasurePreserving.ae hμ
  filter_upwards [ae_all_iff.2 hcoord] with y hy
  by_cases hp : y ∈ A
  · have hmem (u : Fin d → I) : (y,u) ∈ B := hp
    have hu (i : Fin d) : Integrable (fun (u : Fin d → I) => roundOne (y i) (u i)) U := by
      apply (integrable_const (1 : ℝ)).mono'
      · exact (measurable_roundOne.comp
          (measurable_const.prodMk (measurable_pi_apply i))).aestronglyMeasurable
      · apply ae_of_all
        intro u
        rcases roundOne_mem (y i) (u i) with h | h
        · change roundOne (y i) (u i) = 0 at h
          simp [h]
        · change roundOne (y i) (u i) = 1 at h
          simp [h]
    have hU (i : Fin d) :
        (∫ u, roundOne (y i) (u i) ∂U) = y i := by
      have hev := measurePreserving_eval (fun _ : Fin d => (volume : Measure I)) i
      have hmeas : Measurable (roundOne (y i)) :=
        measurable_roundOne.comp (measurable_const.prodMk measurable_id)
      have heq := integral_map (μ := U) hev.measurable.aemeasurable hmeas.aestronglyMeasurable
      rw [hev.map_eq] at heq
      exact heq.symm.trans (by simpa using roundOne_integral (y i) (hy i) id)
    change (∫ u, B.indicator (fun p => x-r p) (y,u) ∂U) =
      A.indicator (fun y => x-∑ i, y i) y
    simp_rw [Set.indicator_of_mem (hmem _), Set.indicator_of_mem hp]
    change (∫ u, x - ∑ i, roundOne (y i) (u i) ∂U) = _
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ (fun i _ => hu i)),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hu i)]
    simp_rw [hU]
  · have hmem (u : Fin d → I) : (y,u) ∉ B := hp
    change (∫ u, B.indicator (fun p => x-r p) (y,u) ∂U) =
      A.indicator (fun y => x-∑ i, y i) y
    simp_rw [Set.indicator_of_notMem (hmem _), Set.indicator_of_notMem hp]
    exact integral_zero _ _

end Chord
