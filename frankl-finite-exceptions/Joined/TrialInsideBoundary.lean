module

public import Joined.TrialBoundaryMarks

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_inside_boundary (γ : Type*) [Fintype γ] [DecidableEq γ]
    (s k m : ℤ) (hk : 1 ≤ k) (hm : 1 ≤ m) (he : k+m = s+1)
    (hs : s < Fintype.card γ) :
    let A := trialFront γ k
    let C := trialBack γ s (m-1)
    Disjoint A C ∧ (A.card : ℤ) = k ∧ (C.card : ℤ)+1 = m ∧
      ∃ p ∈ A, ∃ q ∉ A ∪ C, trialFront γ (k-1) = A.erase p ∧
        trialBack γ s m = insert p C := by
  intro A C
  have h : k+(m-1)=s := by omega
  obtain ⟨ha,hc,hd,hu⟩ := trial_front_back γ s k (m-1)
    (by omega) (by omega) (by omega) (by omega) hs.le
  obtain ⟨p,hp,hp',hi,_⟩ := trial_boundary_marks γ s k m hk (by omega) hs.le
  have hn : (univ \ (A ∪ C)).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (subset_univ _),card_univ]
    have hsum : (A ∪ C).card = (trialFront γ s).card := congrArg card (hu h)
    have hsz := trialFront_size γ (show 0 ≤ s by omega) hs.le
    omega
  obtain ⟨q,hq⟩ := hn
  exact ⟨hd h.le,ha,show ((trialBack γ s (m-1)).card : ℤ)+1=m by omega,
    p,hp,q,(mem_sdiff.mp hq).2,hp',hi he⟩

end Window.Pairs
