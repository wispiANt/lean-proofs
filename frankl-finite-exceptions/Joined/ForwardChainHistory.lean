module

public import Joined.BackwardChainHistory

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- In forward reading, the history contains the inside prefix and
the discarded outside suffix. -/
def forwardChainHistory {a : Parameters} {b : Split a} (i : ℤ) (o : ChainOrders b) :=
  (finiteOrderHistory ((b.K : ℤ)+i).toNat o.1,
    finiteOrderHistory (b.N-((b.g : ℤ)-i).toNat) (Fin.revPerm.trans o.2))

theorem forward_chain_history_nested {a : Parameters} {b : Split a} {i j : ℤ}
    (hij : i ≤ j) {o p : ChainOrders b} (h : forwardChainHistory j o = forwardChainHistory j p) :
    forwardChainHistory i o = forwardChainHistory i p := by
  apply Prod.ext
  · have hI : ((b.K : ℤ)+i).toNat ≤ ((b.K : ℤ)+j).toNat := by omega
    exact finite_order_history_nested hI (congrArg Prod.fst h)
  · have hO : b.N-((b.g : ℤ)-i).toNat ≤ b.N-((b.g : ℤ)-j).toNat := by omega
    exact finite_order_history_nested hO (congrArg Prod.snd h)

theorem forward_chain_history_row {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hO : ((b.g : ℤ)-i).toNat ≤ b.N)
    {o p : ChainOrders b} (h : forwardChainHistory i o = forwardChainHistory i p) :
    (chainOfOrders o).row i = (chainOfOrders p).row i := by
  have hInside := prefix_eq_of_history_eq (congrArg Prod.fst h)
  have hOutside := prefix_eq_of_history_eq (congrArg Prod.snd h)
  change orderedPrefix (Fin.revPerm.trans o.2) (b.N-((b.g : ℤ)-i).toNat) =
    orderedPrefix (Fin.revPerm.trans p.2) (b.N-((b.g : ℤ)-i).toNat) at hOutside
  simp only [ordered_prefix_reverse_complement hO,compl_inj_iff] at hOutside
  rw [chain_row_as_rank_pair hm,chain_row_as_rank_pair hm,hInside,hOutside]

open Classical in
/-- The full forward history exposes a fresh uniform inside label
and removes a uniform outside label, independently. -/
theorem chain_forward_history_transition {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hI₀ : 0 ≤ (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i ≤ b.N)
    (e : ChainOrders b) (F : Row a.n → ℝ) :
    let U := orderedPrefix e.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix e.2 ((b.g : ℤ)-i).toNat
    (𝔼 o ∈ univ.filter (fun o : ChainOrders b => forwardChainHistory i o = forwardChainHistory i e),
      F ((chainOfOrders o).row (i+1))) =
    𝔼 x ∈ Uᶜ, 𝔼 y ∈ V, F (rankPairRow b hm (insert x U,V.erase y)) := by
  intro U V
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let S := univ.filter (fun p => finiteOrderHistory k p = finiteOrderHistory k e.1)
  let T := univ.filter (fun p =>
    finiteOrderHistory (b.N-l) (Fin.revPerm.trans p) =
      finiteOrderHistory (b.N-l) (Fin.revPerm.trans e.2))
  have hS : (univ.filter fun o : ChainOrders b => forwardChainHistory i o = forwardChainHistory i e) =
      S ×ˢ T := by
    ext o
    simp only [S,T,mem_product,mem_filter,mem_univ,true_and,forwardChainHistory,
      Prod.mk.injEq,k,l]
  have hK : ((b.K : ℤ)+(i+1)).toNat = k+1 := by omega
  have hL : ((b.g : ℤ)-(i+1)).toNat = l-1 := by omega
  have hRoomI : k < b.m := by omega
  have hRoomO₀ : 0 < l := by omega
  have hRoomO : l ≤ b.N := by omega
  rw [hS,expect_product]
  change (𝔼 p ∈ S, 𝔼 q ∈ T, F ((chainOfOrders (p,q)).row (i+1))) = _
  simp only [chain_row_as_rank_pair hm,hK,hL]
  have hOut (p : Equiv.Perm (Fin b.m)) :
      (𝔼 q ∈ T, F (rankPairRow b hm (orderedPrefix p (k+1),orderedPrefix q (l-1)))) =
      𝔼 y ∈ V, F (rankPairRow b hm (orderedPrefix p (k+1),V.erase y)) :=
    ordered_prefix_history_deletion_law hRoomO₀ hRoomO e.2
      (fun W => F (rankPairRow b hm (orderedPrefix p (k+1),W)))
  rw [expect_congr rfl (fun p _ => hOut p)]
  exact ordered_prefix_history_addition_law hRoomI e.1
    (fun W => 𝔼 y ∈ V, F (rankPairRow b hm (W,V.erase y)))

end WindowRanks
