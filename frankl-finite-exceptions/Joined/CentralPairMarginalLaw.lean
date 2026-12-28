module

public import Joined.CentralPairConditionalFirst
public import Joined.CentralResidualMoments

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Each order in the disjoint central pair retains its uniform
marginal. -/
theorem central_pair_first_order_marginal {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (F : ChainOrders b → ℝ) :
    (𝔼 o ∈ centralDisjointOrders b, F o.1) = 𝔼 p : ChainOrders b, F p := by
  rw [central_pair_conditioned_first hm hI hO (fun p _ => F p)]
  calc
    _ = 𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
        𝔼 p ∈ centralOrderFiber b U V, F p := by
      refine expect_congr rfl (fun U hU => expect_congr rfl (fun V hV => ?_))
      have hU' : (Uᶜ.powersetCard b.K).Nonempty := by
        rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hU).2]
        omega
      have hV' : (Vᶜ.powersetCard b.g).Nonempty := by
        rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hV).2]
        omega
      have h (X : Row b.m) (hX : X ∈ Uᶜ.powersetCard b.K)
          (Y : Row b.N) (hY : Y ∈ Vᶜ.powersetCard b.g) :
          (𝔼 p ∈ centralOrderFiber b U V, 𝔼 q ∈ centralOrderFiber b X Y, F p) =
            𝔼 p ∈ centralOrderFiber b U V, F p := by
        have hX' : X ∈ slice b.m b.K := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hX).2⟩
        have hY' : Y ∈ slice b.N b.g := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hY).2⟩
        simp only [expect_const (central_order_fiber_nonempty (by omega) (by omega) X Y hX' hY')]
      rw [expect_congr rfl (fun X hX => expect_congr rfl (h X hX)),expect_const hV',expect_const hU']
    _ = _ := (central_row_conditioned_mean (by omega) (by omega) F).symm

/-- The central pair law is unchanged when the two independent
completions and their labels are exchanged. -/
theorem central_pair_swap_mean {a : Parameters} {b : Split a}
    (F : ChainOrders b → ChainOrders b → ℝ) :
    (𝔼 o ∈ centralDisjointOrders b, F o.1 o.2) =
      𝔼 o ∈ centralDisjointOrders b, F o.2 o.1 := by
  refine expect_equiv (Equiv.prodComm _ _) ?_ (fun _ _ => rfl)
  intro o
  simp only [centralDisjointOrders,Equiv.prodComm_apply,mem_filter,mem_univ,true_and,
    Prod.fst_swap,Prod.snd_swap]
  exact disjoint_comm

end WindowRanks
