module

public import Joined.RankPairEncoding

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Taking a remainder within a two-part row subtracts the two
coordinate sets separately. -/
theorem rank_pair_row_difference {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (X Y : RowPair b.m b.N) :
    rankPairRow b hm X \ rankPairRow b hm Y =
      rankPairRow b hm (X.1 \ Y.1,X.2 \ Y.2) := by
  classical
  let I := initialSegment a.n b.m
  have hI (Z : RowPair b.m b.N) : (rankPairRow b hm Z) ∩ I = Z.1.map (rankPairInside b hm) :=
    rankPairRow_inside b hm Z
  have hO (Z : RowPair b.m b.N) : (rankPairRow b hm Z) \ I = Z.2.map (rankPairOutside b hm) :=
    rankPairRow_outside b hm Z
  have hParts (U : Row a.n) : (U ∩ I) ∪ (U \ I) = U := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have hInt : (rankPairRow b hm X \ rankPairRow b hm Y) ∩ I =
      (rankPairRow b hm X ∩ I) \ (rankPairRow b hm Y ∩ I) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  have hOut : (rankPairRow b hm X \ rankPairRow b hm Y) \ I =
      (rankPairRow b hm X \ I) \ (rankPairRow b hm Y \ I) := by
    ext x
    simp only [mem_sdiff]
    tauto
  calc
    _ = ((rankPairRow b hm X \ rankPairRow b hm Y) ∩ I) ∪
        ((rankPairRow b hm X \ rankPairRow b hm Y) \ I) := (hParts _).symm
    _ = _ := by rw [hInt,hOut,hI,hI,hO,hO,rankPairRow,map_sdiff,map_sdiff]

end WindowRanks
