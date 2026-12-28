module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace Chord

theorem pi_add_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ ν : ∀ i, Measure (E i)) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi (fun i => μ i + ν i) =
      ∑ s ∈ (univ : Finset ι).powerset,
        Measure.pi (fun i => if i ∈ s then μ i else ν i) := by
  apply Measure.pi_eq
  intro A _
  have inst (s : Finset ι) (i : ι) :
      IsFiniteMeasure (if i ∈ s then μ i else ν i) := by
    split <;> infer_instance
  simp only [sum_apply, Measure.pi_pi, add_apply]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s _
  have h (i : ι) : (if i ∈ s then μ i else ν i) (A i) =
      if i ∈ s then μ i (A i) else ν i (A i) := by split <;> rfl
  simp only [h, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sdiff_eq_filter]

theorem pi_smul_expansion {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, IsFiniteMeasure (μ i)] (c : ι → ℝ≥0) :
    Measure.pi (fun i => c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  apply Measure.pi_eq
  intro A _
  simp only [smul_apply, Measure.pi_pi]
  rw [← Finset.prod_smul]

end Chord
