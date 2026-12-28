module

public import Joined.BackwardChainHistory

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- Conditional on the full backward history, the next step is an
independent uniform deletion inside and addition outside. -/
theorem chain_backward_history_transition {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i ≤ b.m)
    (hO₀ : 0 ≤ (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (e : ChainOrders b) (F : Row a.n → ℝ) :
    let U := orderedPrefix e.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix e.2 ((b.g : ℤ)-i).toNat
    (𝔼 o ∈ univ.filter (fun o : ChainOrders b => backwardChainHistory i o = backwardChainHistory i e),
      F ((chainOfOrders o).row (i-1))) =
    𝔼 x ∈ U, 𝔼 y ∈ Vᶜ, F (rankPairRow b hm (U.erase x,insert y V)) := by
  classical
  intro U V
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let S := univ.filter (fun p =>
    finiteOrderHistory (b.m-k) (Fin.revPerm.trans p) =
      finiteOrderHistory (b.m-k) (Fin.revPerm.trans e.1))
  let T := univ.filter (fun q => finiteOrderHistory l q = finiteOrderHistory l e.2)
  have hS : (univ.filter fun o : ChainOrders b => backwardChainHistory i o = backwardChainHistory i e) =
      S ×ˢ T := by
    ext o
    simp only [S,T,mem_product,mem_filter,mem_univ,true_and,backwardChainHistory,
      Prod.mk.injEq,k,l]
  have hK : ((b.K : ℤ)+(i-1)).toNat = k-1 := by omega
  have hL : ((b.g : ℤ)-(i-1)).toNat = l+1 := by omega
  have hRoomI₀ : 0 < k := by omega
  have hRoomI : k ≤ b.m := by omega
  have hRoomO : l < b.N := by omega
  rw [hS,expect_product]
  change (𝔼 p ∈ S, 𝔼 q ∈ T, F ((chainOfOrders (p,q)).row (i-1))) = _
  simp only [chain_row_as_rank_pair hm,hK,hL]
  have hOut (p : Equiv.Perm (Fin b.m)) :
      (𝔼 q ∈ T, F (rankPairRow b hm (orderedPrefix p (k-1),orderedPrefix q (l+1)))) =
      𝔼 y ∈ Vᶜ, F (rankPairRow b hm (orderedPrefix p (k-1),insert y V)) :=
    ordered_prefix_history_addition_law hRoomO e.2
      (fun W => F (rankPairRow b hm (orderedPrefix p (k-1),W)))
  rw [expect_congr rfl (fun p _ => hOut p)]
  exact ordered_prefix_history_deletion_law hRoomI₀ hRoomI e.1
    (fun W => 𝔼 y ∈ Vᶜ, F (rankPairRow b hm (W,insert y V)))

end WindowRanks
