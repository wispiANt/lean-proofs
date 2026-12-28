module

public import Joined.Tree.ClippedPartition

@[expose] public section

open Finset Window

namespace WindowTree

/-- Before completion, each prescribed repeat belongs to its designated
recipient, and each augmented row passes the clipped test. -/
def designatedClippedPartition {n b : ℕ} (D : Family n) (I : Row n) (d low high : ℕ)
    (marks : Fin b → Row n) (P : Row n) : Prop :=
  ∃ R : Fin b → Row n, univ.biUnion R = P ∧ Pairwise (fun i j => Disjoint (R i) (R j)) ∧
    ∀ i, marks i ⊆ R i ∧ clippedRowPass D I d low high (R i)

/-- Shifts of free labels preserve the clipped test with fixed
recipient assignments, including the relay from a bottom row. -/
theorem designated_clipped_partition_shift {n b d low high : ℕ} {D : Family n} {I P : Row n}
    (marks : Fin b → Row n) (hmarks : Disjoint (univ.biUnion marks) I) {x y : Fin n}
    (hD : Shifted D) (hpass : designatedClippedPartition D I d low high marks P)
    (hx : x ∈ P) (hy : y ∉ P) (hxM : x ∉ univ.biUnion marks) (hxy : x < y)
    (hI : y ∈ I → x ∈ I) (hsep : ∀ u ∈ P ∩ I, y ∉ I → u < y)
    (hroom : x ∈ I → y ∉ I → b * low < (P ∩ I).card) :
    designatedClippedPartition D I d low high marks (rightShift P x y) := by
  obtain ⟨R,hR,hdis,hvalid⟩ := hpass
  have hyM : y ∉ univ.biUnion marks := by
    intro hyM
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hyM
    apply hy
    rw [← hR]
    exact mem_biUnion.mpr ⟨j,mem_univ _,(hvalid j).1 hj⟩
  obtain ⟨e,he,hfix,htest⟩ := clippedPartition_shift_witness hD R hR hdis (fun i => (hvalid i).2)
    (univ.biUnion marks) hmarks hxM hyM hx hy hxy hI hsep hroom
  refine ⟨fun i => (R i).map e,?_,fun i j hij => (disjoint_map _).mpr (hdis hij),?_⟩
  · rw [← he,← hR]
    ext x
    simp only [mem_biUnion,mem_map,mem_univ,true_and]
    aesop
  · intro i
    exact ⟨fun y hy => mem_map.mpr ⟨y,(hvalid i).1 hy,hfix y (mem_biUnion.mpr ⟨i,mem_univ _,hy⟩)⟩,htest i⟩

end WindowTree
