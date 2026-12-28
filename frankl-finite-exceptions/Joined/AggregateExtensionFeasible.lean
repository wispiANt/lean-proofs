module

public import Joined.ActualAggregateSecondMoment
public import Joined.HiddenPartTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The aggregate extension law is nonempty whenever the grow and
shrink sizes fit in their independent part populations. -/
theorem aggregate_extension_nonempty_of_parts {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (k l : ℕ) (z : ℤ) (hSize : k+l = a.d+a.d)
    (hRank : (k : ℤ) = 2*(b.K : ℤ)+z)
    (U : Row b.m) (V : Row b.N)
    (hFit : if 0 ≤ z then U.card ≤ k ∧ k ≤ b.m ∧ l ≤ V.card else
      k ≤ U.card ∧ V.card ≤ l ∧ l ≤ b.N) :
    (aggregateExtensions b (rankPairRow b hm (U,V)) z).Nonempty := by
  classical
  by_contra h
  have H := aggregate_extension_rank_coordinates b hm k l z hSize hRank U V (fun _ => 1)
  dsimp only at H
  rw [not_nonempty_iff_eq_empty.mp h,expect_empty] at H
  by_cases hz : 0 ≤ z
  · simp only [if_pos hz] at hFit H
    have hV : (V.powersetCard l).Nonempty := powersetCard_nonempty.mpr hFit.2.2
    rw [expect_const hV,expect_supersets_by_extensions U rfl hFit.1] at H
    have hU : (Uᶜ.powersetCard (k-U.card)).Nonempty := by
      rw [powersetCard_nonempty,card_compl,Fintype.card_fin]
      omega
    rw [expect_const hU] at H
    norm_num at H
  · simp only [if_neg hz] at hFit H
    rw [expect_supersets_by_extensions V rfl hFit.2.1] at H
    have hV : (Vᶜ.powersetCard (l-V.card)).Nonempty := by
      rw [powersetCard_nonempty,card_compl,Fintype.card_fin]
      omega
    rw [expect_const hV,expect_const (powersetCard_nonempty.mpr hFit.1)] at H
    norm_num at H

end WindowRanks
