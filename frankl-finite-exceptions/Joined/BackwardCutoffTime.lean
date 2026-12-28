module

public import Joined.BackwardChainHistory
public import Joined.CentralCutoffConditionalNorm

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The forward-in-time index for a backward reading, starting at
the upper endpoint of the full clip. -/
def backwardCutoffTime (M : ℕ) (i : ℤ) : ℕ := ((M : ℤ)-i).toNat

/-- On the cutoff clip, reaching a rank and reaching its backward
time index give the same stopping event. -/
theorem backward_cutoff_time_le_iff (M : ℕ) (i : ℤ) (hi : i ≤ (M : ℤ)) (t : ℕ) :
    backwardCutoffTime M i ≤ t ↔ (M : ℤ)-t ≤ i := by
  have hEq : ((backwardCutoffTime M i : ℕ) : ℤ) = (M : ℤ)-i := by
    unfold backwardCutoffTime
    exact Int.toNat_of_nonneg (by omega)
  omega

/-- After the larger cutoff has been reached, its exact time is
determined by the original backward history, with the perturbation
and private choice fixed. -/
theorem backward_max_cutoff_time_measurable {a : Parameters} {b : Split a}
    {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L) (hf : f.Valid)
    (hm : b.m ≤ a.n) (hK : b.K+M ≤ b.m)
    (u : Fin f.count) (o p σ : ChainOrders b) (t : ℕ)
    (hHist : backwardChainHistory ((M : ℤ)-t) o = backwardChainHistory ((M : ℤ)-t) p) :
    let T (q : ChainOrders b) := backwardCutoffTime M
      (max (f.cutoff q u) (f.cutoff (q.1.trans σ.1,q.2.trans σ.2) u))
    (T o ≤ t ↔ T p ≤ t) ∧ (T o ≤ t → T o = T p) := by
  intro T
  have hB (q : ChainOrders b) : f.cutoff q u ≤ (M : ℤ) := by
    exact_mod_cast (abs_le.mp (private_cutoff_abs_bound f hf q u)).2
  have hComp (j : ℕ) (hj : j ≤ t) : T o ≤ j ↔ T p ≤ j := by
    let i : ℤ := (M : ℤ)-j
    have hI : ((b.K : ℤ)+i).toNat ≤ b.m := by omega
    have hNested : backwardChainHistory i o = backwardChainHistory i p :=
      backward_chain_history_nested (by dsimp [i]; omega : (M : ℤ)-t ≤ i) hHist
    unfold T
    rw [backward_cutoff_time_le_iff _ _ (max_le_iff.mpr ⟨hB o,hB (o.1.trans σ.1,o.2.trans σ.2)⟩),
      backward_cutoff_time_le_iff _ _ (max_le_iff.mpr ⟨hB p,hB (p.1.trans σ.1,p.2.trans σ.2)⟩)]
    exact backward_max_cutoff_measurable f hf hm i hI u o p σ hNested
  refine ⟨hComp t le_rfl,?_⟩
  intro hTo
  have hTp := (hComp t le_rfl).mp hTo
  exact le_antisymm ((hComp (T p) hTp).mpr le_rfl) ((hComp (T o) hTo).mp le_rfl)

end WindowRanks
