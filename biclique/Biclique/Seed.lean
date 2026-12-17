module
public import Biclique.SeedLeft
public import Biclique.SeedReverse
@[expose] public section
namespace Biclique
open Finset
namespace Seed
theorem exWord (a : A) : X (expand (word a)) :=
  ⟨_,word_ok a,fun _ => mem_expand⟩
theorem avoided (W : Finset V) (a : A) (ha : a ∈ safe (W.image Sigma.fst)) :
    Disjoint (expand (word a)) W := by
  rw [disjoint_left]
  intro v h g
  exact disjoint_left.mp (mem_filter.mp ha).2 (mem_expand.mp h) (mem_image_of_mem _ g)
theorem left : Side X Y 11 8 91 88 where
  size := sizeX
  support := by
    intro v
    have h : 0 < (col v.1).card := by
      by_cases e : v.1 < 21
      · rw [col_p _ (mem_filter.mpr ⟨mem_univ _,e⟩)]; decide
      rw [col_j _ (mem_filter.mpr ⟨mem_univ _,le_of_not_gt e⟩)]; decide
    obtain ⟨a,ha⟩ := card_pos.mp h
    exact ⟨_,exWord a,mem_expand.mpr (mem_col.mp ha)⟩
  minimum := by
    intro W hit hw
    have z : (safe (W.image Sigma.fst)).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨v,h,g⟩ := hit _ (exWord a)
      exact disjoint_left.mp (avoided W a ha) h g
    obtain ⟨i,h⟩ := dichotomy _ univ (card_image_le.trans hw)
      (fun _ _ => subset_univ _) (Or.inl z)
    refine ⟨i,card_image_iff.mp ?_,h⟩
    apply le_antisymm card_image_le
    rw [h,st_size]
    exact hw
  residual := by
    classical
    intro W
    by_contra! h
    let C := W.image Sigma.fst
    let L := (safe C).biUnion word
    have sub : expand L ⊆ live X W := by
      intro v hv
      obtain ⟨a,ha,g⟩ := mem_biUnion.mp (mem_expand.mp hv)
      simp only [live, mem_filter, mem_univ, true_and]
      exact ⟨_,exWord a,avoided W a ha,mem_expand.mpr g⟩
    have c : C.card ≤ W.card := card_image_le
    have r := card_le_card sub
    obtain ⟨i,e⟩ := dichotomy C L (by omega) (fun a ha => subset_biUnion_of_mem word ha)
      (Or.inr (by omega))
    rw [e,st_size] at c
    omega
end Seed
open Seed
theorem seed : ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (X Y : Family B),
    Loom X Y 11 8 91 88 :=
  ⟨V,inferInstance,⟨⟨0,⟨0,by decide⟩⟩⟩,X,Y,left,right,ortho⟩
end Biclique
