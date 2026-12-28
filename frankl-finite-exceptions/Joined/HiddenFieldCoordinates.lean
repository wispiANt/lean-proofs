module

public import Joined.PairPoolEncoding
public import Joined.RoundingFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- One part of a hidden field in the ground-set coordinates. -/
noncomputable def hiddenPartRows {n : ℕ} (mode : HiddenFieldMode) (k : ℕ) (X : Row n) : Family n :=
  HiddenFieldMode.rec ((slice n k).filter (X ⊆ ·)) ((slice n k).filter (Disjoint X)) mode

theorem hidden_rows_rank_pair {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (Y : RowPair b.m b.N) :
    rankPairRow b hm Y ∈ F.rows b ↔ Y ∈ slice b.m F.insideSize ×ˢ slice b.N F.outsideSize := by
  let I := initialSegment a.n b.m
  have hI : prefixCount b.m (rankPairRow b hm Y) = Y.1.card := by
    rw [prefixCount,rankPairRow_inside,card_map]
  have hO : (rankPairRow b hm Y \ I).card = Y.2.card := by
    rw [rankPairRow_outside,card_map]
  have hTotal : (rankPairRow b hm Y).card = Y.1.card+Y.2.card := by
    have h := card_sdiff_add_card_inter (rankPairRow b hm Y) I
    change (rankPairRow b hm Y \ I).card+prefixCount b.m (rankPairRow b hm Y) = _ at h
    rw [hI,hO,add_comm] at h
    exact h.symm
  simp only [HiddenField.rows,mem_filter,Window.slice,mem_powersetCard,
    subset_univ,true_and,mem_product,hI,hTotal]
  omega

/-- Containing and avoiding restrictions act independently on the two
parts of the actual hidden set family. -/
theorem hidden_field_conditioning_coordinates {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (X Y : RowPair b.m b.N) :
    rankPairRow b hm Y ∈ F.conditionalRows b (rankPairRow b hm X) ↔
      Y ∈ hiddenPartRows F.mode F.insideSize X.1 ×ˢ hiddenPartRows F.mode F.outsideSize X.2 := by
  classical
  simp only [HiddenField.conditionalRows,hiddenPartRows,mem_product]
  cases F.mode
  · simp only [mem_filter,hidden_rows_rank_pair b hm F Y,mem_product,rankPairRow_subset_iff b hm X Y]
    tauto
  · simp only [mem_filter,hidden_rows_rank_pair b hm F Y,mem_product,rankPairRow_disjoint_iff b hm X Y,PartDisjoint]
    tauto

/-- The actual hidden field is a product of the two uniform conditional
slice averages, including empty conditional populations. -/
theorem hidden_field_value_coordinates {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (X : RowPair b.m b.N) :
    F.value b (rankPairRow b hm X) =
      𝔼 Y ∈ hiddenPartRows F.mode F.insideSize X.1,
      𝔼 Z ∈ hiddenPartRows F.mode F.outsideSize X.2, F.test (rankPairRow b hm (Y,Z)) := by
  have H := expect_equiv (rankPairEquiv b hm)
    (fun Y => (hidden_field_conditioning_coordinates b hm F X Y).symm)
    (fun Y _ => rfl) (f := fun Y => F.test (rankPairRow b hm Y)) (g := F.test)
  rw [expect_product] at H
  unfold HiddenField.value
  rw [show ∀ f : Row a.n → ℝ, expectation (F.conditionalRows b (rankPairRow b hm X)) f =
       (𝔼 x ∈ F.conditionalRows b (rankPairRow b hm X), f x)
       from fun f => (expect_eq_sum_div_card _ _).symm]
  exact H.symm

/-- The hidden test's squared norm around its center is the norm on the
unconditional product slice. -/
theorem hidden_field_deviation_coordinates {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) :
    (F.deviation b)^2 =
      𝔼 Y ∈ slice b.m F.insideSize,
      𝔼 Z ∈ slice b.N F.outsideSize, (F.test (rankPairRow b hm (Y,Z))-F.center)^2 := by
  have H := expect_equiv (rankPairEquiv b hm)
    (fun Y => (hidden_rows_rank_pair b hm F Y).symm)
    (fun Y _ => rfl) (f := fun Y => (F.test (rankPairRow b hm Y)-F.center)^2)
    (g := fun Y => (F.test Y-F.center)^2)
  rw [expect_product] at H
  unfold HiddenField.deviation
  rw [show ∀ f : Row a.n → ℝ, expectation (F.rows b) f = (𝔼 X ∈ F.rows b, f X)
    from fun f => (expect_eq_sum_div_card _ _).symm]
  rw [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  exact H.symm

end WindowRanks
