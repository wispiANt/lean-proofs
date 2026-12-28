module

public import Joined.TrialBoundaryMarks

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_exchange_positions (γ : Type*) [Fintype γ] [DecidableEq γ]
    (s k : ℤ) (hk : 1 ≤ k) (hks : k ≤ s) (hs : s ≤ Fintype.card γ) :
    let A := trialFront γ k
    let C := trialBack γ s (s-k)
    A ⊆ trialFront γ s ∧ C ⊆ trialFront γ s ∧
    C = trialFront γ s \ A ∧ A = trialFront γ s \ C ∧
    ∃ p ∈ A, p ∉ C ∧ trialFront γ (k-1) = A.erase p ∧
      trialBack γ s (s-k+1) = insert p C := by
  intro A C
  have ha : A ⊆ trialFront γ s := trialFront_mono hks
  have hc : C = trialFront γ s \ A := by
    unfold C trialBack
    rw [show s-(s-k)=k by omega]
  obtain ⟨p,hp,hx,hy,_⟩ := trial_boundary_marks γ s k (s-k+1) hk hks hs
  refine ⟨ha,by rw [hc]; exact sdiff_subset,hc,?_,p,hp,?_,hx,?_⟩
  · rw [hc]
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨ha h,fun u => u.2 h⟩,fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩⟩
  · rw [hc]
    exact fun h => (mem_sdiff.mp h).2 hp
  · simpa only [add_sub_cancel_right] using hy (by omega)

end Window.Pairs
