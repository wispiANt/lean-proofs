module

public import Joined.Tree.EmbeddedBadPool

@[expose] public section

open Finset Window

namespace WindowTree

/-- Adding a fixed row of prescribed designations preserves shifting
on the unprescribed labels. This applies equally to an accepted-row
test and a completed-group repair test. -/
theorem designated_free_shift {n : ℕ} (test : Row n → Prop)
    (hshift : ∀ X x y, x ∈ X → y ∉ X → x < y → test X → test (rightShift X x y))
    (F : Row n) {X : Row n} {x y : Fin n} (hx : x ∈ X) (hy : y ∉ X)
    (hyF : y ∉ F) (hxF : x ∉ F) (hxy : x < y) :
    test (X ∪ F) → test (rightShift X x y ∪ F) := by
  have he : rightShift (X ∪ F) x y = rightShift X x y ∪ F := by
    simp only [rightShift, erase_union_distrib, erase_eq_of_notMem hxF, insert_union]
  rw [← he]
  exact hshift _ _ _ (mem_union_left _ hx) (by simp [hy, hyF]) hxy

/-- The real passing test at a completed group stays shifted on the
free part, conditional on the prescribed labels. -/
theorem designated_group_test_shift {n a d K L budget : ℕ}
    {D : Family n} {I F X : Row n} {x y : Fin n}
    (hD : Shifted D) (hx : x ∈ X) (hy : y ∉ X) (hxF : x ∉ F) (hyF : y ∉ F)
    (hxy : x < y) (hparts : y ∈ I → x ∈ I) :
    upperRankRepair D I a d (K+L) budget (X ∪ F) →
      upperRankRepair D I a d (K+L) budget (rightShift X x y ∪ F) := by
  have he : rightShift (X ∪ F) x y = rightShift X x y ∪ F := by
    simp only [rightShift, erase_union_distrib, erase_eq_of_notMem hxF, insert_union]
  rw [← he]
  exact upperRankRepair_shift hD (mem_union_left _ hx) (by simp [hy, hyF]) hxy hparts

/-- Two blocks of free labels and two prescribed recipient sets form
disjoint augmented pools whenever the two recipient sets are
disjoint and no prescribed label is used in either free block. -/
theorem designated_blocks_disjoint {n : ℕ} (P Q F G : Row n)
    (hPQ : Disjoint P Q) (hFG : Disjoint F G)
    (hfree : Disjoint (P ∪ Q) (F ∪ G)) :
    Disjoint (P ∪ F) (Q ∪ G) := by
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨hPQ,hfree.mono subset_union_left subset_union_right⟩,
    ⟨(hfree.mono subset_union_right subset_union_left).symm,hFG⟩⟩

end WindowTree
