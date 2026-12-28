module

public import Joined.MergerOrderLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The test on the pair of rows in product coordinates, with the
independent private choices already averaged. -/
noncomputable def groupPassProduct {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M) (i j : ℤ)
    (P : Row ((univ : Row a.n) ∩ initialSegment a.n b.m).card ×
      Row ((univ : Row a.n) ∩ initialSegment a.n b.m).card)
    (Q : Row ((univ : Row a.n) \ initialSegment a.n b.m).card ×
      Row ((univ : Row a.n) \ initialSegment a.n b.m).card) : ℝ :=
  let e := (((univ : Row a.n) ∩ initialSegment a.n b.m).orderEmbOfFin rfl).toEmbedding
  let f := (((univ : Row a.n) \ initialSegment a.n b.m).orderEmbOfFin rfl).toEmbedding
  ∑ u, ∑ v, D.weight u * E.weight v *
    (if D.pass u i (P.1.map e ∪ Q.1.map f) ∧ E.pass v j (P.2.map e ∪ Q.2.map f)
      then 1 else 0)

/-- The ordinary joint pass probability in (24.1) is the product
average over the two disjoint-pair laws. -/
theorem group_joint_disjoint_product {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M) (i j : ℤ)
    (hm : startInside b r i + startInside b t j ≤
      ((univ : Row a.n) ∩ initialSegment a.n b.m).card)
    (hN : startOutside b r i + startOutside b t j ≤
      ((univ : Row a.n) \ initialSegment a.n b.m).card) :
    let m := ((univ : Row a.n) ∩ initialSegment a.n b.m).card
    let N := ((univ : Row a.n) \ initialSegment a.n b.m).card
    let A := startInside b r i
    let B := startOutside b r i
    let C := startInside b t j
    let d := startOutside b t j
    groupJoint D E false i j =
      𝔼 P ∈ (slice m A ×ˢ slice m C).filter (fun P => (P.1 ∩ P.2).card = 0),
        𝔼 Q ∈ (slice N B ×ˢ slice N d).filter (fun Q => (Q.1 ∩ Q.2).card = 0),
          groupPassProduct D E i j P Q := by
  classical
  dsimp only
  have H := ordered_exact_start_product_law hm hN (groupPassProduct D E i j)
  simp only [Finset.expect_eq_sum_div_card] at H ⊢
  rw [← H]
  unfold groupJoint expectation
  simp only [Bool.false_and, Bool.false_eq_true, if_false, GroupRankTests.row,
    aggregateSegment, orderedSegment, map_map, Function.Embedding.trans_refl, groupPassProduct] <;> rfl

/-- The earlier-start joint pass probability in (24.1) is the
one-overlap/disjoint product average for the actual group tests. -/
theorem group_joint_earlier_overlap {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M) (i j : ℤ)
    (hi : D.low < i) (ha : 0 < ((r*b.K : ℕ) : ℤ)+i) (hb : 0 ≤ ((r*b.g : ℕ) : ℤ)-i)
    (hc : 0 < startInside b t j)
    (hm : startInside b r i - 1 + startInside b t j ≤
      ((univ : Row a.n) ∩ initialSegment a.n b.m).card)
    (hN : startOutside b r i + 1 + startOutside b t j ≤
      ((univ : Row a.n) \ initialSegment a.n b.m).card) :
    let m := ((univ : Row a.n) ∩ initialSegment a.n b.m).card
    let N := ((univ : Row a.n) \ initialSegment a.n b.m).card
    let A := startInside b r i
    let B := startOutside b r i
    let C := startInside b t j
    let d := startOutside b t j
    groupJoint D E true i j =
      𝔼 P ∈ (slice m A ×ˢ slice m C).filter (fun P => (P.1 ∩ P.2).card = 1),
        𝔼 Q ∈ (slice N B ×ˢ slice N d).filter (fun Q => (Q.1 ∩ Q.2).card = 0),
          groupPassProduct D E i j P Q := by
  classical
  dsimp only
  have hA : 0 < startInside b r i := by unfold startInside; omega
  have hAI : startInside b r (i-1) = startInside b r i - 1 := by unfold startInside; omega
  have hBO : startOutside b r (i-1) = startOutside b r i + 1 := by unfold startOutside; omega
  have H := ordered_earlier_start_product_law hA hc hm hN (groupPassProduct D E i j)
  simp only [Finset.expect_eq_sum_div_card] at H ⊢
  rw [← H]
  unfold groupJoint expectation
  simp only [Bool.true_and, decide_eq_true_eq, if_pos hi, hAI,hBO, GroupRankTests.row,
    aggregateSegment, orderedSegment, map_map, Function.Embedding.trans_refl, groupPassProduct] <;> rfl

end WindowRanks
