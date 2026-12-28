module

public import Chord.IndependentUnitLaw
public import Chord.FiniteVariation

@[expose] public section

/-! Independent cutoff probabilities as a linear test of one coordinate. -/

open MeasureTheory Set

namespace Chord

noncomputable def independentLowerTail {d : ℕ} {m : Fin d → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (b : ℝ) : ℝ :=
  (Measure.pi (fun i => (μ i).measure)).real {y : Fin d → ℝ | ∑ i, y i ≤ b}

theorem independentLowerTail_replace {n : ℕ} {m : Fin (n+1) → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (b : ℝ) (i : Fin (n+1)) :
    ∃ f : ℝ → ℝ, (∀ ν : UnitLaw (m i), Integrable f ν.measure) ∧
      ∀ ν : UnitLaw (m i), independentLowerTail (Function.update μ i ν) b = ∫ z, f z ∂ν.measure := by
  classical
  let Q := Measure.pi (fun j : Fin n => (μ (i.succAbove j)).measure)
  let S (b : ℝ) := {y : Fin n → ℝ | ∑ j, y j ≤ b}
  let f (z : ℝ) := Q.real (S (b-z))
  have hS (t : ℝ) : MeasurableSet (S t) := measurableSet_le (measurable_iidSum n) measurable_const
  have hanti : Antitone f := fun x y h =>
    measureReal_mono (fun _ hz => le_trans hz (sub_le_sub_left h b))
  refine ⟨f,fun ν => ?_,fun ν => ?_⟩
  · exact (integrable_const (1 : ℝ)).mono_nonneg hanti.measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => measureReal_nonneg) (ae_of_all _ fun _ => measureReal_le_one)
  · let γ (j : Fin (n+1)) := ((Function.update μ i ν) j).measure
    let P := Measure.pi γ
    let A := {y : Fin (n+1) → ℝ | ∑ i, y i ≤ b}
    let B := {p : ℝ × (Fin n → ℝ) | p.1+∑ j, p.2 j ≤ b}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    have hB : MeasurableSet B :=
      measurableSet_le (measurable_fst.add ((measurable_iidSum n).comp measurable_snd))
        measurable_const
    have he := measurePreserving_piFinSuccAbove γ i
    have hγi : γ i = ν.measure := by simp [γ]
    have hγj (j : Fin n) : γ (i.succAbove j) = (μ (i.succAbove j)).measure := by
      simp [γ]
    have hmap : P.map e = ν.measure.prod Q := by
      change (Measure.pi γ).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i) = _
      rw [he.map_eq,hγi,show (fun j => γ (i.succAbove j)) = (fun j => (μ (i.succAbove j)).measure)
        from funext hγj]
    have hpre : e ⁻¹' B = A := by
      ext y
      change y i+(∑ j : Fin n, y (i.succAbove j)) ≤ b ↔ _
      exact (congrArg (· ≤ b) (Fin.sum_univ_succAbove y i).symm).to_iff
    change P.real A = _
    rw [← hpre, ← map_measureReal_apply e.measurable hB, hmap, ← integral_indicator_one hB]
    rw [integral_prod (μ := ν.measure) (ν := Q)
      (B.indicator (1 : (ℝ × (Fin n → ℝ)) → ℝ)) ((integrable_const _).indicator hB)]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    change (∫ y, B.indicator (1 : (ℝ × (Fin n → ℝ)) → ℝ) (z,y) ∂Q) = Q.real (S (b-z))
    rw [← integral_indicator_one (hS (b-z))]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    have heq : (z,y) ∈ B ↔ y ∈ S (b-z) := by
      change z+(∑ j, y j) ≤ b ↔ (∑ j, y j) ≤ b-z
      rw [le_sub_iff_add_le, add_comm z]
    by_cases h : y ∈ S (b-z)
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (heq.mpr h), Pi.one_apply]
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (heq.not.mpr h)]

end Chord
