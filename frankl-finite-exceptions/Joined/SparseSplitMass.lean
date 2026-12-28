module

public import Joined.SparseAtoms
public import Joined.SplitLaw

@[expose] public section

/-! Identifying the explicit atoms with the uniform-slice count law. -/

open Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace Diffuse

theorem split_count_mass {α : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [DiscreteMeasurableSpace (Finset α)]
    (L R : Finset α) (hd : Disjoint L R) (h y : ℕ) :
    ((uniformOfFinset ((L ∪ R).powersetCard h)).map
      (fun X => (X ∩ L).card)).real {y} =
        splitAtom (L.card + R.card) L.card h y := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    uniformOfFinset_apply, Finset.card_powersetCard, Finset.card_union_of_disjoint hd,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hy : y ≤ h
  · rw [split_fiber_card _ _ hd h y hy, splitAtom, ite_eq_left hy, Nat.add_sub_cancel_left]
    push_cast
    rfl
  · rw [splitAtom, ite_eq_right hy]
    have hfilter : (((L ∪ R).powersetCard h).filter fun X => (X ∩ L).card = y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨hcard, heq⟩ := (Finset.mem_filter.mp hX).imp
        (fun h => (Finset.mem_powersetCard.mp h).2) id
      apply hy
      rw [← heq, ← hcard]
      exact Finset.card_le_card Finset.inter_subset_left
    rw [hfilter]
    simp
end Diffuse
