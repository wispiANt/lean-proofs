module

public import Joined.Tree.ActualReservedPairThreshold
public import Joined.Tree.ClippedNesting

@[expose] public section

open Finset Window
open scoped Pointwise

namespace WindowTree

/-- Enlarging a private prefix read preserves all central and
reserve positions that have already been exposed. -/
theorem private_prefix_read_mono {m s a k : ℕ} :
    Monotone (privatePositionBlock m s a k) := by
  intro x y h p hp
  simp only [privatePositionBlock,mem_union,orderInterval,map_refl,mem_filter,mem_univ,true_and] at hp ⊢
  rcases hp with ⟨hs,he⟩ | ⟨hs,he⟩
  · exact Or.inl ⟨hs,he.trans_le (Nat.add_le_add_left (min_le_min_left k h) s)⟩
  · exact Or.inr ⟨hs,he.trans_le (Nat.add_le_add_left (Nat.sub_le_sub_right h k) a)⟩

/-- A private read from the far end of a central block is nested
as well. It keeps the central endpoint and starts its reserve
after exhausting the central labels. -/
theorem private_suffix_read_mono {m s a k : ℕ} (hk : k ≤ s) :
    Monotone (privateSuffixPositionBlock m s a k) := by
  intro x y h p hp
  have hmin := min_le_min_left k h
  have hx := (min_le_left k x).trans hk
  have hy := (min_le_left k y).trans hk
  simp only [privateSuffixPositionBlock,privatePositionBlock,mem_union,orderInterval,map_refl,
    mem_filter,mem_univ,true_and,Nat.sub_add_cancel hx,Nat.sub_add_cancel hy] at hp ⊢
  rcases hp with ⟨hs,he⟩ | ⟨hs,he⟩
  · exact Or.inl ⟨(Nat.sub_le_sub_left hmin s).trans hs,he⟩
  · exact Or.inr ⟨hs,he.trans_le (Nat.add_le_add_left (Nat.sub_le_sub_right h k) a)⟩

private theorem nested_adjacent_insert {α : Type*} [DecidableEq α] (U V : Finset α)
    (hs : U ⊆ V) (hc : U.card+1 = V.card) :
    ∃ x ∈ V, x ∉ U ∧ V = insert x U := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (V \ U).card by rw [card_sdiff_of_subset hs]; omega)
  obtain ⟨hx,hxu⟩ := mem_sdiff.mp hx
  refine ⟨x,hx,hxu,(eq_of_subset_of_card_le (insert_subset hx hs) ?_).symm⟩
  rw [card_insert_of_notMem hxu,hc]

/-- A passing single-row test is preserved by moving down one
rank along any two nested private reads in the separated
parts. The exact adjacent sizes include the bottom step. -/
theorem private_nested_adjacent_passing {n k g L M : ℕ} {F : Family n} (hF : Shifted F)
    (I O : Row n) (hd : Disjoint I O)
    (hsep : ∀ x ∈ I, ∀ y ∈ O, x < y)
    (X X' Y Y' : Row n) (hX : X ⊆ I) (hY' : Y' ⊆ O)
    (hleft : X' ⊆ X) (hright : Y ⊆ Y')
    (hK : X'.card+1 = X.card) (hg : Y.card+1 = Y'.card)
    (hroom : k-M < X.card)
    (hpass : clippedPartition F I 1 (k+g) (k-M) (k+L) (X∪Y)) :
    clippedPartition F I 1 (k+g) (k-M) (k+L) (X'∪Y') := by
  obtain ⟨x,hx,hx',heX⟩ := nested_adjacent_insert X' X hleft hK
  obtain ⟨y,hy,hy',heY⟩ := nested_adjacent_insert Y Y' hright hg
  have hxY : x ∉ Y := fun hxY => disjoint_left.mp hd (hX hx) (hY' (hright hxY))
  have hyX : y ∉ X := fun hyX => disjoint_left.mp hd (hX hyX) (hY' hy)
  have he : X'∪Y' = insert y ((X∪Y).erase x) := by
    rw [heY,union_insert,erase_union_distrib,erase_eq_of_notMem hxY,heX,erase_insert hx']
  have hcard : ((X∪Y)∩I).card = X.card := by
    congr 1
    ext w
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨hm,hI⟩ => hm.elim id (fun h => (disjoint_left.mp hd hI (hY' (hright h))).elim),
      fun hw => ⟨Or.inl hw,hX hw⟩⟩
  rw [he]
  exact clippedPartition_shift_in_pool hF hpass (mem_union_left _ hx)
    (notMem_union.mpr ⟨hyX,hy'⟩) (hsep _ (hX hx) _ (hY' hy))
    (fun _ => hX hx) (fun x hx _ => hsep x (mem_inter.mp hx).2 y (hY' hy))
    (fun _ _ => by simpa only [one_mul,hcard] using hroom)

end WindowTree
