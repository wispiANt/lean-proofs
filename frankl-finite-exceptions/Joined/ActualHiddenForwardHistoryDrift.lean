module

public import Joined.ChainFirstStopTransition
public import Joined.ForwardChainHistory
public import Joined.HiddenFieldCoordinates
public import Joined.HiddenProductStepDrift
public import Joined.HiddenProductUniformDrift
public import Joined.UniformPrefix

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- Conditioned on the full forward history, the hidden field has the outside
deletion drift, since the inside addition is conditionally centered. -/
theorem chain_hidden_field_forward_history_drift {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (F : HiddenField a) (i : ℤ)
    (hI₀ : 0 ≤ (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i ≤ b.N)
    (he : F.insideSize ≤ b.m)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.K : ℤ)+i).toNat+1 ≤ F.insideSize)
      (((b.K : ℤ)+i).toNat+1+F.insideSize ≤ b.m) F.mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.g : ℤ)-i).toNat ≤ F.outsideSize)
      (((b.g : ℤ)-i).toNat+F.outsideSize ≤ b.N) F.mode)
    (e : ChainOrders b) :
    let U := orderedPrefix e.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix e.2 ((b.g : ℤ)-i).toNat
    let G (B : Row b.N) := 𝔼 A ∈ hiddenPartRows F.mode F.insideSize U,
      F.test (rankPairRow b hm (A,B))
    (𝔼 o ∈ univ.filter (fun o : ChainOrders b => forwardChainHistory i o = forwardChainHistory i e),
      (F.value b ((chainOfOrders o).row (i+1))-F.value b ((chainOfOrders e).row i))) =
      hiddenPartDeletionDrift F.mode F.outsideSize G V := by
  classical
  intro U V G
  let S := univ.filter (fun o : ChainOrders b => forwardChainHistory i o = forwardChainHistory i e)
  have hS : S.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hCardI : U.card = ((b.K : ℤ)+i).toNat := prefix_permutation_card e.1 (by omega)
  have hCardO : V.card = ((b.g : ℤ)-i).toNat := prefix_permutation_card e.2 (by omega)
  have hNU : Uᶜ.Nonempty := by rw [← card_pos,card_compl,Fintype.card_fin,hCardI]; omega
  have hNV : V.Nonempty := by rw [← card_pos,hCardO]; omega
  rw [expect_sub_distrib,expect_const hS,
    chain_forward_history_transition hm i hI₀ hI hO₀ hO e (F.value b),chain_row_as_rank_pair hm e i]
  have H := hidden_product_mixed_step_drift F.mode V U (by rw [hCardO]; exact hFitO)
    (by rw [hCardI]; exact hFitI) he (fun B A => F.test (rankPairRow b hm (A,B)))
  dsimp only at H
  simp only [expect_sub_distrib,expect_const hNU,expect_const hNV] at H
  simp only [hidden_field_value_coordinates]
  convert H using 1
  simp_rw [expect_comm (hiddenPartRows F.mode F.insideSize _)]
  rw [expect_comm Uᶜ V]

end WindowRanks
