module

public import Joined.Tree.InitialDeletion
public import Joined.Window.Defs

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

/-- Removing initial labels from the inside of a product slice
increases the passing probability for the actual shifted family.
Use its upward closure on unrestricted intermediate sets, and use
the original family on both slices. -/
theorem delete_initial_product_passing {n k l : ℕ} (A D B : Row n) (F : Family n)
    (hF : Shifted F) (hsize : ∀ X ∈ F, X.card = k+l)
    (hd : Disjoint D A) (hB : Disjoint (A∪D) B) (hk : k ≤ A.card)
    (hmin : ∀ x ∈ D, ∀ y ∈ A, x < y) :
    (𝔼 X ∈ (A∪D).powersetCard k, 𝔼 Y ∈ B.powersetCard l, if X∪Y ∈ F then (1 : ℝ) else 0) ≤
      𝔼 X ∈ A.powersetCard k, 𝔼 Y ∈ B.powersetCard l, if X∪Y ∈ F then (1 : ℝ) else 0 := by
  classical
  rw [expect_comm,expect_comm (s := A.powersetCard k)]
  refine expect_le_expect fun Y hY => ?_
  let f (T : Row n) : ℝ := if ∃ U ∈ F, U ⊆ T∪Y then 1 else 0
  have hY' := mem_powersetCard.mp hY
  have hEq (S : Row n) (hS : S ⊆ A∪D) (T : Row n) (hT : T ∈ S.powersetCard k) :
      f T = if T∪Y ∈ F then (1 : ℝ) else 0 := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
    have hdis := hB.mono (hsub.trans hS) hY'.1
    have hh : (T∪Y).card = k+l := by rw [card_union_of_disjoint hdis,hcard,hY'.2]
    have he : (∃ U ∈ F, U ⊆ T∪Y) ↔ T∪Y ∈ F := by
      constructor
      · rintro ⟨U,hU,hsub⟩
        have hEq := eq_of_subset_of_card_le hsub (by rw [hh,hsize U hU])
        exact hEq ▸ hU
      · exact fun hx => ⟨_,hx,subset_rfl⟩
    simp only [f,he]
  have hab (T : Row n) (hT : T ⊆ A∪D) (x : Fin n) (hx : x ∈ D)
      (y : Fin n) (hy : y ∈ (A∪D) \ T) (hxy : x < y) :
      f (insert x T) ≤ f (insert y T) := by
    dsimp only [f]
    by_cases hx' : ∃ U ∈ F, U ⊆ insert x T ∪ Y
    · have hpass := hx'
      obtain ⟨U,hU,hsub⟩ := hx'
      have he : ∃ V ∈ F, V ⊆ insert y T ∪ Y := by
        by_cases h : U ⊆ T∪Y
        · exact ⟨U,hU,h.trans (union_subset_union (subset_insert _ _) subset_rfl)⟩
        · have hxU : x ∈ U := by
            by_contra hxU
            apply h
            intro t ht
            have ht' := hsub ht
            simp only [mem_union,mem_insert] at ht' ⊢
            exact ht'.elim (fun h => h.elim (fun e => (hxU (e ▸ ht)).elim) Or.inl) Or.inr
          have hyY : y ∉ Y := fun h => disjoint_left.mp hB (mem_sdiff.mp hy).1 (hY'.1 h)
          have hyU : y ∉ U := fun h => by
            have ht := hsub h
            simp [hxy.ne', (mem_sdiff.mp hy).2,hyY] at ht
          refine ⟨rightShift U x y,hF U x y hU hxU hyU hxy,?_⟩
          intro t ht
          simp only [rightShift,mem_insert,mem_erase] at ht
          rcases ht with rfl | ⟨hn,hu⟩
          · exact mem_union_left _ (mem_insert_self ..)
          · have hu' := hsub hu
            simp only [mem_union,mem_insert,hn,false_or] at hu'
            exact hu'.elim (fun h => mem_union_left _ (mem_insert_of_mem h)) (mem_union_right _)
      rw [if_pos hpass,if_pos he]
    · rw [if_neg hx']
      split <;> norm_num
  have hb := delete_initial_slice_mean A D hd k hk f hmin hab
  unfold smean at hb
  rwa [expect_congr rfl (hEq _ subset_rfl),expect_congr rfl (hEq _ subset_union_left)] at hb

end WindowTree
