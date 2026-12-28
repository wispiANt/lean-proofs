module

public import Joined.Tree.DeletionLinkProbabilities
public import Joined.Tree.RejectionProduct

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 850000 in
/-- The actual reduced two-part rejection test has small inner product
with a linear score on each part. The inside link is charged to the
original experiment, the outside link to the next reduced rank. -/
theorem deleted_rejection_linear_correlation {n : ℕ}
    (A D B : Row n) (F : Family n) (hF : Shifted F)
    (hAD : Disjoint A D) (hB : Disjoint (A∪D) B) (hD : D.Nonempty)
    (hmin : ∀ z ∈ D, ∀ x ∈ A, z < x) (horder : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkA : k < A.card) (hlB : l < B.card)
    (hsmall : 2*k*D.card ≤ (A∪D).card) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmass : (𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l,
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤ δ)
    (hinside : (2/(D.card : ℝ))*(𝔼 XY ∈ (A∪D).powersetCard k ×ˢ B.powersetCard l,
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤ ((k : ℝ)/A.card)*δ)
    (houtside : ((l : ℝ)/(B.card-(l-1) : ℕ))*(𝔼 XY ∈ A.powersetCard (k+1) ×ˢ B.powersetCard (l-1),
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤ ((l : ℝ)/B.card)*δ)
    (a b : Fin n → ℝ) (ha : ∑ x ∈ A, a x = 0) (hb : ∑ y ∈ B, b y = 0)
    (haV : (k : ℝ)/A.card*(∑ x ∈ A, (a x)^2) ≤ 1)
    (hbV : (l : ℝ)/B.card*(∑ y ∈ B, (b y)^2) ≤ 1) :
    |𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l,
      if XY.1∪XY.2 ∉ F then (∑ x ∈ XY.1, a x)+(∑ y ∈ XY.2, b y) else 0| ≤
      2*Real.sqrt 20*δ^(5/8 : ℝ) := by
  classical
  let R (X Y : Row n) := if X∪Y ∉ F then (1 : ℝ) else 0
  have hR (X Y : Row n) : R X Y ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [R]
    split <;> simp
  have hparts : Disjoint A B := hB.mono_left subset_union_left
  have hin (x : Fin n) (hx : x ∈ A) :
      smean A k (fun X => smean B l (fun Y => if x ∈ X then R X Y else 0)) ≤ ((k : ℝ)/A.card)*δ := by
    unfold smean
    rw [← expect_product (f := fun XY => if x ∈ XY.1 then R XY.1 XY.2 else 0)]
    refine le_trans ?_ ((shifted_deleted_inside_link_probability A D B F hF hAD hB hD x hx
      (fun z hz => hmin z hz x hx) k l hkA.le hsmall).trans hinside)
    apply le_of_eq
    refine expect_congr rfl fun XY _ => ?_
    by_cases h : x ∈ XY.1 <;> simp [R,h]
  have hout (y : Fin n) (hy : y ∈ B) :
      smean B l (fun Y => smean A k (fun X => if y ∈ Y then R X Y else 0)) ≤ ((l : ℝ)/B.card)*δ := by
    unfold smean
    rw [expect_comm,← expect_product (f := fun XY => if y ∈ XY.2 then R XY.1 XY.2 else 0)]
    refine le_trans ?_ ((shifted_outside_rejection_link_probability A B F hF hparts horder y k l hkA hl hlB.le).trans houtside)
    apply le_of_eq
    refine expect_congr rfl fun XY _ => ?_
    by_cases h : y ∈ XY.2 <;> simp [R,h]
  have hm : smean A k (fun X => smean B l (R X)) ≤ δ := by
    unfold smean
    rwa [← expect_product (f := fun XY => R XY.1 XY.2)]
  have hm' : smean B l (fun Y => smean A k (fun X => R X Y)) ≤ δ := by
    unfold smean
    rw [expect_comm]
    exact hm
  have hi := product_rejection_linear_correlation A B k l hk hkA hlB.le R hR δ hδ hδ1 hm hin a ha haV
  have ho := product_rejection_linear_correlation B A l k hl hlB hkA.le (fun Y X => R X Y)
    (fun Y X => hR X Y) δ hδ hδ1 hm' hout b hb hbV
  unfold smean at hi ho
  rw [expect_comm,← expect_product (f := fun XY => R XY.1 XY.2*(∑ y ∈ XY.2, b y))] at ho
  rw [← expect_product (f := fun XY => R XY.1 XY.2*(∑ x ∈ XY.1, a x))] at hi
  have he : (𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l,
      if XY.1∪XY.2 ∉ F then (∑ x ∈ XY.1, a x)+(∑ y ∈ XY.2, b y) else 0) =
      (𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l, R XY.1 XY.2*(∑ x ∈ XY.1, a x)) +
      (𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l, R XY.1 XY.2*(∑ y ∈ XY.2, b y)) := by
    rw [← expect_add_distrib]
    apply expect_congr rfl
    intro XY _
    rw [← mul_add]
    by_cases h : XY.1∪XY.2 ∉ F <;> simp [R,h]
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hi ho).trans_eq (by ring))

end WindowTree
