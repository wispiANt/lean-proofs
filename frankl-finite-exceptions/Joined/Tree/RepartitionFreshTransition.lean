module

public import Joined.Tree.RepartitionProduct

@[expose] public section

open Finset WindowSlices
open scoped BigOperators

namespace WindowTree

/-- When the fresh row is sampled in the whole complement, the actual
uniform half-union transition is exactly the inclusion operator whose
degree bounds are used in the repartition argument. -/
theorem fresh_repartition_transition {α : Type*} [DecidableEq α]
    (I X : Finset α) (k : ℕ) (hX : X ∈ I.powersetCard k)
    (f : Finset α → ℝ) :
    (𝔼 Y ∈ (I \ X).powersetCard k, 𝔼 Z ∈ (X∪Y).powersetCard k, f Z) = repartitionStep I k f X := by
  obtain ⟨hx,hk⟩ := mem_powersetCard.mp hX
  let G (U : Finset α) := 𝔼 Z ∈ U.powersetCard k, f Z
  change (𝔼 Y ∈ (I \ X).powersetCard k, G (X∪Y)) =
    𝔼 U ∈ (I.powersetCard (2*k)).filter (fun U => X ⊆ U), G U
  have hdis (Y : Finset α) (hy : Y ∈ (I \ X).powersetCard k) : Disjoint X Y :=
    disjoint_left.mpr fun x hx' hy' => (mem_sdiff.mp ((mem_powersetCard.mp hy).1 hy')).2 hx'
  refine expect_nbij (fun Y => X∪Y) ?_ (fun _ _ => rfl) ?_ ?_
  · intro Y hy
    obtain ⟨hy',hky⟩ := mem_powersetCard.mp hy
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hx (hy'.trans sdiff_subset),?_⟩,subset_union_left⟩
    rw [card_union_of_disjoint (hdis Y hy),hk,hky,two_mul]
  · intro Y hy Z hz he
    have hback (U : Finset α) (hU : U ∈ (I \ X).powersetCard k) : (X∪U) \ X = U := by
      ext x
      simp only [mem_sdiff,mem_union]
      have h : x ∈ X → x ∉ U := fun hx => disjoint_left.mp (hdis U hU) hx
      tauto
    exact (hback Y hy).symm.trans ((congrArg (fun U : Finset α => U \ X) he).trans (hback Z hz))
  · intro U hU
    obtain ⟨hU,hXU⟩ := mem_filter.mp hU
    obtain ⟨hUI,hUk⟩ := mem_powersetCard.mp hU
    refine ⟨U \ X,mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨hUI (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,?_⟩,?_⟩
    · rw [card_sdiff_of_subset hXU,hUk,hk]; omega
    · change X∪(U \ X) = U
      rw [union_comm,sdiff_union_of_subset hXU]

/-- The exact unrestricted-fresh reference for a two-part split is the
product of the inclusion transitions on the two actual parts. -/
theorem fresh_product_repartition_transition {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I X : Finset α) (J Y : Finset β) (k l : ℕ)
    (hX : X ∈ I.powersetCard k) (hY : Y ∈ J.powersetCard l) (f : Finset α → Finset β → ℝ) :
    (𝔼 U ∈ (I \ X).powersetCard k, 𝔼 V ∈ (J \ Y).powersetCard l,
      𝔼 P ∈ (X∪U).powersetCard k, 𝔼 Q ∈ (Y∪V).powersetCard l, f P Q) =
    repartitionProductPower I J k l 1 f X Y := by
  refine (expect_congr rfl fun U _ => expect_comm (t := (X∪U).powersetCard k) ..).trans ?_
  simp_rw [fresh_repartition_transition J Y l hY]
  rw [fresh_repartition_transition I X k hX]
  rfl

end WindowTree
