module

public import Joined.BackwardHistoryTransition

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A statistic of the actual backward increment has the
uniform deletion/addition law conditionally on the backward history. -/
theorem chain_backward_history_increment {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (i : ℤ)
    (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i ≤ b.m)
    (hO₀ : 0 ≤ (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (o : ChainOrders b) (F : Row a.n → ℝ) (ψ : ℝ → ℝ) :
    let U := orderedPrefix o.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix o.2 ((b.g : ℤ)-i).toNat
    (𝔼 p ∈ univ.filter (fun p : ChainOrders b => backwardChainHistory i p = backwardChainHistory i o),
      ψ (F ((chainOfOrders p).row (i-1))-F ((chainOfOrders p).row i))) =
      𝔼 x ∈ U, 𝔼 y ∈ Vᶜ, ψ (F (rankPairRow b hm (U.erase x,insert y V))-
        F (rankPairRow b hm (U,V))) := by
  intro U V
  have hk : ((b.K : ℤ)+i).toNat ≤ b.m := by omega
  have H := chain_backward_history_transition hm i hI₀ hI hO₀ hO o
    (fun A => ψ (F A-F ((chainOfOrders o).row i)))
  let S := univ.filter (fun p : ChainOrders b => backwardChainHistory i p = backwardChainHistory i o)
  have he : (𝔼 p ∈ S, ψ (F ((chainOfOrders p).row (i-1))-F ((chainOfOrders p).row i))) =
      𝔼 p ∈ S, ψ (F ((chainOfOrders p).row (i-1))-F ((chainOfOrders o).row i)) := by
    apply expect_congr rfl
    intro p hp
    rw [backward_chain_history_row hm i hk (mem_filter.mp hp).2]
  rw [show (univ.filter (fun p : ChainOrders b => backwardChainHistory i p = backwardChainHistory i o)) = S from rfl,he]
  dsimp only at H
  rw [chain_row_as_rank_pair hm o i] at H ⊢
  exact H

end WindowRanks
