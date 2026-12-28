module

public import Joined.AggregateExtensionFeasible
public import Joined.CentralAggregateMoments
public import Joined.CentralCutoffConditionalNorm

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Every aggregate extension in the finite pair error is feasible
throughout the short window. -/
theorem central_aggregate_window_feasible {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (hm : b.m ≤ a.n) (hK : M ≤ b.K) (hg : M ≤ b.g)
    (hI : 2*(b.K+M) ≤ b.m) (hO : 2*(b.g+M) ≤ b.N) (hSize : b.K+b.g = a.d)
    (hL : L ≤ (M : ℤ)) (o : ChainOrders b × ChainOrders b)
    (ho : o ∈ centralDisjointOrders b) (z : ℤ) (hz : z ∈ Ioc (-2*(M : ℤ)) (max 0 (L+L))) :
    (aggregateExtensions b ((chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0) z).Nonempty := by
  let U := orderedPrefix o.1.1 b.K
  let U' := orderedPrefix o.2.1 b.K
  let V := orderedPrefix o.1.2 b.g
  let V' := orderedPrefix o.2.2 b.g
  have hRow (p : ChainOrders b) : (chainOfOrders p).row 0 =
      rankPairRow b hm (orderedPrefix p.1 b.K,orderedPrefix p.2 b.g) := by
    rw [chain_row_as_rank_pair hm]
    simp
  have hDisj := (mem_filter.mp ho).2
  rw [hRow o.1,hRow o.2,rankPairRow_disjoint_iff b hm] at hDisj
  obtain ⟨hDj₁,hDj₂⟩ : Disjoint U U' ∧ Disjoint V V' := hDisj
  have hCardI : (U ∪ U').card = b.K+b.K := by
    have hU : U.card = b.K := prefix_permutation_card o.1.1 (by omega)
    have hU' : U'.card = b.K := prefix_permutation_card o.2.1 (by omega)
    rw [card_union_of_disjoint hDj₁,hU,hU']
  have hCardO : (V ∪ V').card = b.g+b.g := by
    have hV : V.card = b.g := prefix_permutation_card o.1.2 (by omega)
    have hV' : V'.card = b.g := prefix_permutation_card o.2.2 (by omega)
    rw [card_union_of_disjoint hDj₂,hV,hV']
  have hUnion : (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0 =
      rankPairRow b hm (U ∪ U',V ∪ V') := by
    rw [hRow o.1,hRow o.2]
    simp only [rankPairRow,Prod.fst,Prod.snd,map_union]
    dsimp only [U,U',V,V']
    ac_rfl
  obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp hz
  let k := (2*(b.K : ℤ)+z).toNat
  let l := (2*(b.g : ℤ)-z).toNat
  have hk : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg (by omega)
  have hl : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg (by omega)
  have hkl : k+l = a.d+a.d := by exact_mod_cast (show (k : ℤ)+l = (a.d : ℤ)+a.d by omega)
  rw [hUnion]
  apply aggregate_extension_nonempty_of_parts hm k l z hkl hk
  rw [hCardI,hCardO]
  split_ifs <;> omega

/-- A private clip of width zero has no pair aggregate or cutoff
error, including when a population is empty. -/
theorem pair_aggregate_zero_width {a : Parameters} {b : Split a} {L : ℤ}
    (f : PrivateRankTests b 0 L) (hf : f.Valid) (hL : L = 0) :
    pairAggregateError f = 0 := by
  have hCut (o : ChainOrders b) (u : Fin f.count) : (f.cutoff o u : ℝ) = 0 := by
    have h := private_cutoff_abs_bound f hf o u
    simpa only [Nat.cast_zero,abs_nonpos_iff] using h
  unfold pairAggregateError Window.expectation
  simp [hL,hCut]

end WindowRanks
