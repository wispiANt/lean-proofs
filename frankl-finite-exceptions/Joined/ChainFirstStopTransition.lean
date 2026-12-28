module

public import Joined.FirstStopLabelKernel
public import Joined.OrderPrefixTransitions

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem chain_row_as_rank_pair {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (o : ChainOrders b) (i : ℤ) :
    (chainOfOrders o).row i = rankPairRow b hm
      (orderedPrefix o.1 ((b.K : ℤ)+i).toNat,orderedPrefix o.2 ((b.g : ℤ)-i).toNat) := by
  rw [chain_row_prefix hm]
  unfold rankPairRow
  rw [rank_pair_inside_eq,rank_pair_outside_eq]

/-- Conditioned on an actual chain row, the forward step adds a uniform
unused inside label and deletes a uniform present outside label,
independently. -/
theorem chain_conditioned_forward_step {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hI₀ : 0 ≤ (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i ≤ b.N)
    (e : ChainOrders b) (F : Row a.n → ℝ) :
    let U := orderedPrefix e.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix e.2 ((b.g : ℤ)-i).toNat
    (𝔼 o ∈ univ.filter (fun o : ChainOrders b => (chainOfOrders o).row i = (chainOfOrders e).row i),
      F ((chainOfOrders o).row (i+1))) =
    𝔼 x ∈ Uᶜ, 𝔼 y ∈ V, F (rankPairRow b hm (insert x U,V.erase y)) := by
  classical
  intro U V
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let S := univ.filter (fun p => orderedPrefix p k = U)
  let T := univ.filter (fun q => orderedPrefix q l = V)
  have hS : (univ.filter fun o : ChainOrders b => (chainOfOrders o).row i = (chainOfOrders e).row i) =
      S ×ˢ T := by
    ext o
    simp only [S,T,mem_product,mem_filter,mem_univ,true_and,chain_row_as_rank_pair hm]
    rw [(rankPairRow_injective b hm).eq_iff]
    simp only [Prod.mk.injEq,k,l,U,V]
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
    ordered_prefix_deletion_law hRoomO₀ hRoomO e.2
      (fun W => F (rankPairRow b hm (orderedPrefix p (k+1),W)))
  rw [expect_congr rfl (fun p _ => hOut p)]
  exact ordered_prefix_addition_law hRoomI e.1
    (fun W => 𝔼 y ∈ V, F (rankPairRow b hm (W,V.erase y)))

/-- Conditioned on an actual chain row, the backward step deletes a uniform
present inside label and adds a uniform unused outside label,
independently. -/
theorem chain_conditioned_backward_step {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i ≤ b.m)
    (hO₀ : 0 ≤ (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (e : ChainOrders b) (F : Row a.n → ℝ) :
    let U := orderedPrefix e.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix e.2 ((b.g : ℤ)-i).toNat
    (𝔼 o ∈ univ.filter (fun o : ChainOrders b => (chainOfOrders o).row i = (chainOfOrders e).row i),
      F ((chainOfOrders o).row (i-1))) =
    𝔼 x ∈ U, 𝔼 y ∈ Vᶜ, F (rankPairRow b hm (U.erase x,insert y V)) := by
  classical
  intro U V
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  let S := univ.filter (fun p => orderedPrefix p k = U)
  let T := univ.filter (fun q => orderedPrefix q l = V)
  have hS : (univ.filter fun o : ChainOrders b => (chainOfOrders o).row i = (chainOfOrders e).row i) =
      S ×ˢ T := by
    ext o
    simp only [S,T,mem_product,mem_filter,mem_univ,true_and,chain_row_as_rank_pair hm]
    rw [(rankPairRow_injective b hm).eq_iff]
    simp only [Prod.mk.injEq,k,l,U,V]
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
    ordered_prefix_addition_law hRoomO e.2
      (fun W => F (rankPairRow b hm (orderedPrefix p (k-1),W)))
  rw [expect_congr rfl (fun p _ => hOut p)]
  exact ordered_prefix_deletion_law hRoomI₀ hRoomI e.1
    (fun W => 𝔼 y ∈ Vᶜ, F (rankPairRow b hm (W,insert y V)))

open Classical in
/-- The first-stop probability at a specified observed chain row
averages the next-label first-stop kernel over the unused inside labels. -/
theorem chain_conditioned_first_stop_mass {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (i : ℤ) (hi : -(M : ℤ) ≤ i)
    (hI₀ : 0 ≤ (b.K : ℤ)+i) (hI : (b.K : ℤ)+i < b.m)
    (hO₀ : 0 < (b.g : ℤ)-i) (hO : (b.g : ℤ)-i ≤ b.N)
    (e : ChainOrders b) :
    let U := orderedPrefix e.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix e.2 ((b.g : ℤ)-i).toNat
    (𝔼 o ∈ univ.filter (fun o : ChainOrders b => (chainOfOrders o).row i = (chainOfOrders e).row i),
      ∑ u, f.weight u*(if f.cutoff o u = i then (1 : ℝ) else 0)) =
    Finset.expect Uᶜ (fun x : Fin b.m => Finset.expect V (fun y : Fin b.N =>
      private_rank_mean f i (rankPairRow b hm (U,V)) -
        private_rank_mean f (i+1) (rankPairRow b hm (insert x U,V.erase y)))) := by
  classical
  intro U V
  let S := univ.filter (fun o : ChainOrders b => (chainOfOrders o).row i = (chainOfOrders e).row i)
  have hS : S.Nonempty := ⟨e,by simp [S]⟩
  have hStop (o : ChainOrders b) (ho : o ∈ S) :
      (∑ u, f.weight u*(if f.cutoff o u = i then (1 : ℝ) else 0)) =
      private_rank_mean f i ((chainOfOrders e).row i) -
        private_rank_mean f (i+1) ((chainOfOrders o).row (i+1)) := by
    rw [private_cutoff_first_stop_mass f hf o i hi,(mem_filter.mp ho).2]
  rw [expect_congr rfl hStop,expect_sub_distrib,expect_const hS,
    chain_conditioned_forward_step hm i hI₀ hI hO₀ hO e (private_rank_mean f (i+1)),
    chain_row_as_rank_pair hm]
  have hU : Uᶜ.Nonempty := by
    have hCard : U.card = ((b.K : ℤ)+i).toNat := prefix_permutation_card e.1 (by omega)
    rw [← card_pos,card_compl,Fintype.card_fin,hCard]
    omega
  have hV : V.Nonempty := by
    have hCard : V.card = ((b.g : ℤ)-i).toNat := prefix_permutation_card e.2 (by omega)
    rw [← card_pos,hCard]
    omega
  simp only [expect_sub_distrib,expect_const hU,expect_const hV]
  rfl

end WindowRanks
