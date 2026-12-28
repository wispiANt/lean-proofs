module

public import Joined.CentralPairDisintegration
public import Joined.FrozenAggregateCoordinates
public import Joined.HiddenFieldTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- A uniform subsystem of a uniformly sampled row is uniform at its
new size. -/
theorem shrinking_slice_tower {n k l : ℕ} (hkl : l ≤ k) (hk : k ≤ n) (F : Row n → ℝ) :
    (𝔼 U ∈ slice n k, 𝔼 A ∈ U.powersetCard l, F A) = 𝔼 A ∈ slice n l, F A := by
  let S := slice n k
  let T := slice n l
  have hFilter (U : Row n) : T.filter (· ⊆ U) = U.powersetCard l := by
    ext A
    simp only [T,slice,mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  have hS (U : Row n) (hU : U ∈ S) : (T.filter (· ⊆ U)).card = k.choose l := by
    rw [hFilter,card_powersetCard,(mem_powersetCard.mp hU).2]
  have hT (A : Row n) (hA : A ∈ T) : (S.filter (A ⊆ ·)).card = (n-l).choose (k-l) := by
    have H := card_filter_powersetCard_subset A (univ : Row n) k (subset_univ A)
      ((mem_powersetCard.mp hA).2.trans_le hkl)
    simpa only [S,slice,card_univ,Fintype.card_fin,(mem_powersetCard.mp hA).2] using H
  have H := WindowTree.expect_regular_incidence S T (fun U A => A ⊆ U) hS hT (fun _ A => F A)
  rw [← expect_congr rfl (fun U _ => expect_congr (hFilter U) (fun _ _ => rfl))]
  refine H.trans (expect_congr rfl (fun A hA => expect_const ?_ _))
  let a := (n-l).choose (k-l)
  have ha : 0 < a := Nat.choose_pos (by omega)
  exact card_pos.mp (by rw [hT A hA]; exact ha)

theorem rank_pair_aggregate_membership {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (z : ℤ) (hsize : k+l = a.d+a.d)
    (hoff : (k : ℤ) = 2*(b.K : ℤ)+z) (X : RowPair b.m b.N) :
    X ∈ slice b.m k ×ˢ slice b.N l ↔ rankPairRow b hm X ∈ aggregateRank b z := by
  let I := initialSegment a.n b.m
  have hI : prefixCount b.m (rankPairRow b hm X) = X.1.card := by
    rw [prefixCount,rankPairRow_inside,card_map]
  have hO : (rankPairRow b hm X \ I).card = X.2.card := by
    rw [rankPairRow_outside,card_map]
  have hTotal : (rankPairRow b hm X).card = X.1.card+X.2.card := by
    have h := card_sdiff_add_card_inter (rankPairRow b hm X) I
    change (rankPairRow b hm X \ I).card+prefixCount b.m (rankPairRow b hm X) = _ at h
    rw [hI,hO,add_comm] at h
    exact h.symm
  simp only [aggregateRank,mem_filter,Window.slice,mem_powersetCard,subset_univ,true_and,
    mem_product,hI,hTotal,← hoff,Nat.cast_inj]
  omega

theorem aggregate_extension_rank_coordinates {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (z : ℤ) (hsize : k+l = a.d+a.d) (hoff : (k : ℤ) = 2*(b.K : ℤ)+z)
    (U : Row b.m) (V : Row b.N) (F : Row a.n → ℝ) :
    let P := if 0 ≤ z then (slice b.m k).filter (U ⊆ ·) else U.powersetCard k
    let Q := if 0 ≤ z then V.powersetCard l else (slice b.N l).filter (V ⊆ ·)
    (𝔼 Y ∈ aggregateExtensions b (rankPairRow b hm (U,V)) z, F Y) =
    𝔼 A ∈ P, 𝔼 B ∈ Q, F (rankPairRow b hm (A,B)) := by
  classical
  intro P Q
  have hSet (X : RowPair b.m b.N) :
      X ∈ P ×ˢ Q ↔ rankPairRow b hm X ∈ aggregateExtensions b (rankPairRow b hm (U,V)) z := by
    have H := rank_pair_aggregate_membership b hm k l z hsize hoff X
    unfold aggregateExtensions
    simp only [mem_filter,← H,mem_product,rankPairRow_inside,rankPairRow_outside,map_subset_map]
    by_cases h : 0 ≤ z
    · simp only [P,Q,if_pos h,mem_product,mem_filter,mem_powersetCard,Window.slice,subset_univ,true_and]
      tauto
    · simp only [P,Q,if_neg h,mem_product,mem_filter,mem_powersetCard,Window.slice,subset_univ,true_and]
      tauto
  have H := expect_equiv (rankPairEquiv b hm) hSet (fun X _ => rfl)
    (f := fun X => F (rankPairRow b hm X)) (g := F)
  rw [expect_product] at H
  exact H.symm

/-- Extending the central aggregate by growing one part and shrinking
the other gives the uniform aggregate of the specified rank. -/
theorem central_aggregate_extension_marginal {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (k l : ℕ) (z : ℤ) (hsize : k+l = a.d+a.d) (hoff : (k : ℤ) = 2*(b.K : ℤ)+z)
    (hFit : if 0 ≤ z then b.K+b.K ≤ k ∧ l ≤ b.g+b.g else k ≤ b.K+b.K ∧ b.g+b.g ≤ l)
    (F : Row a.n → ℝ) :
    (𝔼 o ∈ centralDisjointOrders b,
      𝔼 A ∈ aggregateExtensions b ((chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0) z, F A) =
    𝔼 A ∈ aggregateRank b z, F A := by
  classical
  have hRow (o : ChainOrders b) : (chainOfOrders o).row 0 =
      rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g) := by
    rw [chain_row_prefix hm]
    simp [rankPairRow,rank_pair_inside_eq,rank_pair_outside_eq]
  have hUnion (U U' : Row b.m) (V V' : Row b.N) :
      rankPairRow b hm (U,V) ∪ rankPairRow b hm (U',V') =
        rankPairRow b hm (U ∪ U',V ∪ V') := by
    simp only [rankPairRow,map_union]
    exact union_union_union_comm _ _ _ _
  simp only [hRow,hUnion]
  rw [central_pair_aggregate_disintegration hm hI hO (fun U V U' V' =>
    𝔼 A ∈ aggregateExtensions b (rankPairRow b hm (U ∪ U',V ∪ V')) z, F A)]
  have hConst (U : Row b.m) (hU : U ∈ slice b.m (b.K+b.K))
      (V : Row b.N) (hV : V ∈ slice b.N (b.g+b.g)) :
      (𝔼 X ∈ U.powersetCard b.K, 𝔼 Y ∈ V.powersetCard b.g,
        𝔼 A ∈ aggregateExtensions b (rankPairRow b hm (X ∪ U \ X,Y ∪ V \ Y)) z, F A) =
      𝔼 A ∈ aggregateExtensions b (rankPairRow b hm (U,V)) z, F A := by
    have hU' : (U.powersetCard b.K).Nonempty := by rw [powersetCard_nonempty,(mem_powersetCard.mp hU).2]; omega
    have hV' : (V.powersetCard b.g).Nonempty := by rw [powersetCard_nonempty,(mem_powersetCard.mp hV).2]; omega
    rw [expect_congr (s := U.powersetCard b.K) rfl (fun X hX =>
      expect_congr (s := V.powersetCard b.g) rfl (fun Y hY => by
        rw [union_sdiff_of_subset (mem_powersetCard.mp hX).1,union_sdiff_of_subset (mem_powersetCard.mp hY).1]))]
    rw [expect_const hV',expect_const hU']
  rw [expect_congr (s := slice b.m (b.K+b.K)) rfl (fun U hU =>
    expect_congr (s := slice b.N (b.g+b.g)) rfl (hConst U hU))]
  rw [frozen_aggregate_rank_expectation b hm k l z hsize hoff]
  simp only [aggregate_extension_rank_coordinates b hm k l z hsize hoff]
  by_cases hz : 0 ≤ z
  · rw [if_pos hz] at hFit
    simp only [if_pos hz]
    have H (U : Row b.m) :
        (𝔼 V ∈ slice b.N (b.g+b.g), 𝔼 A ∈ (slice b.m k).filter (U ⊆ ·),
          𝔼 B ∈ V.powersetCard l, F (rankPairRow b hm (A,B))) =
        𝔼 A ∈ (slice b.m k).filter (U ⊆ ·),
          𝔼 V ∈ slice b.N (b.g+b.g), 𝔼 B ∈ V.powersetCard l, F (rankPairRow b hm (A,B)) :=
      expect_comm _ _ _
    simp only [H,shrinking_slice_tower hFit.2 hO]
    exact containing_field_tower_finite univ _ _ hFit.1 _
  · rw [if_neg hz] at hFit
    simp only [if_neg hz]
    have H (U : Row b.m) :
        (𝔼 V ∈ slice b.N (b.g+b.g), 𝔼 A ∈ U.powersetCard k,
          𝔼 B ∈ (slice b.N l).filter (V ⊆ ·), F (rankPairRow b hm (A,B))) =
        𝔼 A ∈ U.powersetCard k,
          𝔼 V ∈ slice b.N (b.g+b.g), 𝔼 B ∈ (slice b.N l).filter (V ⊆ ·), F (rankPairRow b hm (A,B)) :=
      expect_comm _ _ _
    have hAway (A : Row b.m) :
        (𝔼 V ∈ slice b.N (b.g+b.g), 𝔼 B ∈ (slice b.N l).filter (V ⊆ ·),
          F (rankPairRow b hm (A,B))) =
        𝔼 B ∈ slice b.N l, F (rankPairRow b hm (A,B)) :=
      containing_field_tower_finite univ _ _ hFit.2 (fun B => F (rankPairRow b hm (A,B)))
    simp only [H,hAway]
    exact shrinking_slice_tower hFit.1 hI _

end WindowRanks
