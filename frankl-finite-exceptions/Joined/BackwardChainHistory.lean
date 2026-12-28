module

public import Joined.ChainFirstStopTransition
public import Joined.ClippedCutoff
public import Joined.OrderPrefixTransitions

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The backward history records the inside suffix already discarded
and the outside prefix already exposed. -/
def backwardChainHistory {a : Parameters} {b : Split a} (i : ℤ) (o : ChainOrders b) :=
  (finiteOrderHistory (b.m-((b.K : ℤ)+i).toNat) (Fin.revPerm.trans o.1),
    finiteOrderHistory ((b.g : ℤ)-i).toNat o.2)

/-- Lower ranks in the backward reading retain the entire earlier
history. -/
theorem backward_chain_history_nested {a : Parameters} {b : Split a} {i j : ℤ}
    (hij : i ≤ j) {o p : ChainOrders b} (h : backwardChainHistory i o = backwardChainHistory i p) :
    backwardChainHistory j o = backwardChainHistory j p := by
  apply Prod.ext
  · have hI : b.m-((b.K : ℤ)+j).toNat ≤ b.m-((b.K : ℤ)+i).toNat := by omega
    exact finite_order_history_nested hI (congrArg Prod.fst h)
  · have hO : ((b.g : ℤ)-j).toNat ≤ ((b.g : ℤ)-i).toNat := by omega
    exact finite_order_history_nested hO (congrArg Prod.snd h)

/-- The observed row is determined by the backward history. -/
theorem backward_chain_history_row {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hI : ((b.K : ℤ)+i).toNat ≤ b.m)
    {o p : ChainOrders b} (h : backwardChainHistory i o = backwardChainHistory i p) :
    (chainOfOrders o).row i = (chainOfOrders p).row i := by
  have hInside := prefix_eq_of_history_eq (congrArg Prod.fst h)
  have hOutside := prefix_eq_of_history_eq (congrArg Prod.snd h)
  change orderedPrefix (Fin.revPerm.trans o.1) (b.m-((b.K : ℤ)+i).toNat) =
    orderedPrefix (Fin.revPerm.trans p.1) (b.m-((b.K : ℤ)+i).toNat) at hInside
  simp only [ordered_prefix_reverse_complement hI,compl_inj_iff] at hInside
  rw [chain_row_as_rank_pair hm,chain_row_as_rank_pair hm,hInside,hOutside]

/-- Relabelling both part orders preserves equality of backward
histories. -/
theorem backward_chain_history_relabel {a : Parameters} {b : Split a} (i : ℤ)
    (o p σ : ChainOrders b) (h : backwardChainHistory i o = backwardChainHistory i p) :
    backwardChainHistory i (o.1.trans σ.1,o.2.trans σ.2) =
      backwardChainHistory i (p.1.trans σ.1,p.2.trans σ.2) := by
  have eqHist {n k : ℕ} {u v : Equiv.Perm (Fin n)}
      (hEq : finiteOrderHistory k u = finiteOrderHistory k v) (e : Equiv.Perm (Fin n)) :
      finiteOrderHistory k (u.trans e) = finiteOrderHistory k (v.trans e) := by
    funext t
    have ht := congrFun hEq t
    by_cases hk : t.val < k
    · simp only [finiteOrderHistory,if_pos hk,Option.some.injEq] at ht
      simp [finiteOrderHistory,hk,ht]
    · simp [finiteOrderHistory,hk]
  apply Prod.ext
  · change finiteOrderHistory _ (Fin.revPerm.trans (o.1.trans σ.1)) =
      finiteOrderHistory _ (Fin.revPerm.trans (p.1.trans σ.1))
    rw [← Equiv.trans_assoc,← Equiv.trans_assoc]
    exact eqHist (congrArg Prod.fst h) σ.1
  · exact eqHist (congrArg Prod.snd h) σ.2

/-- The larger of the original and perturbed cutoffs is a stopping
time when the two chains are read from high ranks down. -/
theorem backward_max_cutoff_measurable {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (i : ℤ) (hI : ((b.K : ℤ)+i).toNat ≤ b.m)
    (u : Fin f.count) (o p σ : ChainOrders b)
    (h : backwardChainHistory i o = backwardChainHistory i p) :
    i ≤ max (f.cutoff o u) (f.cutoff (o.1.trans σ.1,o.2.trans σ.2) u) ↔
      i ≤ max (f.cutoff p u) (f.cutoff (p.1.trans σ.1,p.2.trans σ.2) u) := by
  by_cases hi : -(M : ℤ) < i
  · rw [le_max_iff,le_max_iff,clipped_chain_survival f hf o u i hi,
      clipped_chain_survival f hf p u i hi,
      clipped_chain_survival f hf (o.1.trans σ.1,o.2.trans σ.2) u i hi,
      clipped_chain_survival f hf (p.1.trans σ.1,p.2.trans σ.2) u i hi]
    rw [backward_chain_history_row hm i hI h,
      backward_chain_history_row hm i hI (backward_chain_history_relabel i o p σ h)]
  · have hLo : -(M : ℤ) ≤ L := (hf.2.2 u).2.2.2.2.2.2.1
    have lower (q : ChainOrders b) : i ≤ f.cutoff q u :=
      (le_of_not_gt hi).trans (clippedCutoff_bounds _ _ hLo _).1
    exact iff_of_true ((lower o).trans (le_max_left _ _)) ((lower p).trans (le_max_left _ _))

end WindowRanks
