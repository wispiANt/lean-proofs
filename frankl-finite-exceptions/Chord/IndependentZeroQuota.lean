module

public import Chord.IndependentQuota
public import Chord.FiniteBenchmarkStrict
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Chord

theorem independentLowerTail_zero {d : ℕ} {m : Fin d → ℝ}
    (μ : ∀ i, UnitLaw (m i)) :
    independentLowerTail μ 0 = ∏ i, (μ i).measure.real {0} := by
  let P := Measure.pi (fun i => (μ i).measure)
  have h (i : Fin d) : ∀ᵐ y ∂P, 0 ≤ y i :=
    (measurePreserving_eval (fun j => (μ j).measure) i).quasiMeasurePreserving.ae
      ((μ i).support.mono fun _ ht => ht.1)
  have hA : {y : Fin d → ℝ | ∑ i, y i ≤ 0} =ᵐ[P]
      Set.pi univ (fun _ : Fin d => ({0} : Set ℝ)) := by
    filter_upwards [ae_all_iff.mpr h] with y hy
    simp only [Set.mem_pi,Set.mem_univ,Set.mem_singleton_iff,true_implies]
    constructor
    · intro hsum j
      exact le_antisymm ((Finset.single_le_sum (f := y) (fun i _ => hy i)
        (Finset.mem_univ j)).trans hsum) (hy j)
    · intro hall
      simp [hall]
  change P.real _ = _
  rw [Measure.real,measure_congr hA]
  change ((Measure.pi (fun i => (μ i).measure)) (Set.pi univ (fun _ => {0}))).toReal = _
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  rfl

end Chord
