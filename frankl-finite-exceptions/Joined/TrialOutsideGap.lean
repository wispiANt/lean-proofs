module

public import Joined.TrialBoundaryMarks

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_outside_gap (γ : Type*) [Fintype γ] [DecidableEq γ]
    (t k m : ℤ) (hk : 0 ≤ k) (hm : 0 ≤ m) (he : k+m+1 = t)
    (ht : t ≤ Fintype.card γ) :
    let B := trialFront γ k
    let D := trialBack γ t m
    Disjoint B D ∧ (B.card : ℤ) = k ∧ (D.card : ℤ) = m ∧
      ∃ r ∉ B ∪ D, trialFront γ (k+1) = insert r B := by
  intro B D
  obtain ⟨hb,hd,hbd,_⟩ := trial_front_back γ t k m hk (by omega) hm (by omega) ht
  obtain ⟨r,hr,hr',_,hh⟩ := trial_boundary_marks γ t (k+1) m (by omega) (by omega) ht
  rw [add_sub_cancel_right] at hr'
  refine ⟨hbd (by omega),hb,hd,r,?_,?_⟩
  · unfold B D
    rw [hr']
    exact fun h => (mem_union.mp h).elim (notMem_erase _ _) (hh (by omega))
  · unfold B
    rw [hr',insert_erase hr]

end Window.Pairs
