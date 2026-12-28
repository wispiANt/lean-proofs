module

public import Joined.TrialFrontBack

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_boundary_marks (γ : Type*) [Fintype γ] [DecidableEq γ] (t k m : ℤ)
    (hk : 1 ≤ k) (hkt : k ≤ t) (ht : t ≤ Fintype.card γ) :
    ∃ p ∈ trialFront γ k, trialFront γ (k-1) = (trialFront γ k).erase p ∧
      (k+m = t+1 → trialBack γ t m = insert p (trialBack γ t (m-1))) ∧
      (k+m = t → p ∉ trialBack γ t m) := by
  have hs : trialFront γ (k-1) ⊆ trialFront γ k := trialFront_mono (by omega)
  have hd : (trialFront γ k \ trialFront γ (k-1)).card = 1 := by
    rw [card_sdiff_of_subset hs]
    have h₁ := trialFront_size γ (show 0 ≤ k by omega) (by omega)
    have h₂ := trialFront_size γ (show 0 ≤ k-1 by omega) (by omega)
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hd
  have he (x : γ) : x ∈ trialFront γ k ∧ x ∉ trialFront γ (k-1) ↔ x = p := by
    rw [← mem_sdiff,hp,mem_singleton]
  have hpk := (he p).mpr rfl
  refine ⟨p,hpk.1,?_,?_,?_⟩
  · ext x
    rw [mem_erase,ne_eq,← he]
    exact ⟨fun h => ⟨fun u => u.2 h,hs h⟩,fun h => Classical.byContradiction fun hn => h.1 ⟨h.2,hn⟩⟩
  · intro h
    unfold trialBack
    rw [show t-m=k-1 by omega,show t-(m-1)=k by omega]
    have hst : trialFront γ k ⊆ trialFront γ t := trialFront_mono hkt
    ext x
    simp only [mem_sdiff,mem_insert,← he]
    by_cases hx : x ∈ trialFront γ k
    · simp [hx,hst hx]
    · have hn : x ∉ trialFront γ (k-1) := fun hh => hx (hs hh)
      simp [hx,hn]
  · intro h
    unfold trialBack
    rw [show t-m=k by omega]
    exact fun hu => (mem_sdiff.mp hu).2 hpk.1

end Window.Pairs
