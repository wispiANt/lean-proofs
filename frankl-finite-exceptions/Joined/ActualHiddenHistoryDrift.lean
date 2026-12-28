module

public import Joined.BackwardHistoryTransition
public import Joined.ChainFirstStopTransition
public import Joined.HiddenFieldCoordinates
public import Joined.HiddenProductStepDrift
public import Joined.HiddenProductUniformDrift
public import Joined.UniformPrefix

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Conditioned on the full backward history, the hidden field has the inside
deletion drift, since the outside addition is conditionally centered. -/
theorem chain_hidden_field_backward_history_drift {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (F : HiddenField a) (i : ℤ)
    (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i ≤ b.m)
    (hO₀ : 0 ≤ (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (he : F.outsideSize ≤ b.N)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.K : ℤ)+i).toNat ≤ F.insideSize)
      (((b.K : ℤ)+i).toNat+F.insideSize ≤ b.m) F.mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.g : ℤ)-i).toNat+1 ≤ F.outsideSize)
      (((b.g : ℤ)-i).toNat+1+F.outsideSize ≤ b.N) F.mode)
    (e : ChainOrders b) :
    let U := orderedPrefix e.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix e.2 ((b.g : ℤ)-i).toNat
    let G (A : Row b.m) := 𝔼 B ∈ hiddenPartRows F.mode F.outsideSize V,
      F.test (rankPairRow b hm (A,B))
    (𝔼 o ∈ univ.filter (fun o : ChainOrders b => backwardChainHistory i o = backwardChainHistory i e),
      (F.value b ((chainOfOrders o).row (i-1))-F.value b ((chainOfOrders e).row i))) =
      hiddenPartDeletionDrift F.mode F.insideSize G U := by
  classical
  intro U V G
  let S := univ.filter (fun o : ChainOrders b => backwardChainHistory i o = backwardChainHistory i e)
  have hS : S.Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hCardI : U.card = ((b.K : ℤ)+i).toNat := prefix_permutation_card e.1 (by omega)
  have hCardO : V.card = ((b.g : ℤ)-i).toNat := prefix_permutation_card e.2 (by omega)
  have hNU : U.Nonempty := by rw [← card_pos,hCardI]; omega
  have hNV : Vᶜ.Nonempty := by rw [← card_pos,card_compl,Fintype.card_fin,hCardO]; omega
  rw [expect_sub_distrib,expect_const hS,
    chain_backward_history_transition hm i hI₀ hI hO₀ hO e (F.value b),chain_row_as_rank_pair hm e i]
  have H := hidden_product_mixed_step_drift F.mode U V (by rw [hCardI]; exact hFitI)
    (by rw [hCardO]; exact hFitO) he (fun A B => F.test (rankPairRow b hm (A,B)))
  dsimp only at H
  simp only [expect_sub_distrib,expect_const hNV,expect_const hNU] at H
  simp only [hidden_field_value_coordinates]
  exact H

end WindowRanks
