module

public import Chord.IndependentQuota

@[expose] public section

/-! Acceptance at a closed quota below the total mean has probability
strictly below one. -/

open MeasureTheory Set

namespace Chord

theorem independentLowerTail_lt_one_of_mean_gt {d : ℕ} {m : Fin d → ℝ}
    (μ : ∀ i, UnitLaw (m i)) {b : ℝ} (hb : b < ∑ i, m i) : independentLowerTail μ b < 1 := by
  let P := Measure.pi (fun i => (μ i).measure)
  let A := {y : Fin d → ℝ | ∑ i, y i ≤ b}
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum d) measurable_const
  change P.real A < 1
  by_contra! h
  have he : P.real A = 1 := le_antisymm measureReal_le_one h
  have hnull : P Aᶜ = 0 := by
    have h' := probReal_compl_eq_one_sub (μ := P) hA
    rw [he,sub_self,measureReal_def,ENNReal.toReal_eq_zero_iff] at h'
    exact h'.resolve_right (measure_ne_top _ _)
  have hcut : ∀ᵐ y ∂P, (∑ i, y i) ≤ b := by
    have h' := measure_eq_zero_iff_ae_notMem.mp hnull
    exact h'.mono fun _ h => not_not.mp h
  have hE (i : Fin d) : MeasurePreserving (Function.eval i) P (μ i).measure :=
    measurePreserving_eval (fun j => (μ j).measure) i
  have hI (i : Fin d) : Integrable (fun y : Fin d → ℝ => y i) P :=
    (hE i).integrable_comp_of_integrable (μ i).integrable_id
  have hM : (∫ y : Fin d → ℝ, ∑ i, y i ∂P) = ∑ i, m i := by
    rw [integral_finsetSum _ (fun i _ => hI i)]
    apply Finset.sum_congr rfl
    intro i _
    change (∫ y, id (Function.eval i y) ∂P) = m i
    rw [← integral_map (hE i).measurable.aemeasurable aestronglyMeasurable_id,
      (hE i).map_eq]
    exact (μ i).mean
  have hle := integral_mono_ae (integrable_finsetSum _ (fun i _ => hI i)) (integrable_const b) hcut
  rw [hM,integral_const,probReal_univ,one_smul] at hle
  exact hb.not_ge hle

end Chord
