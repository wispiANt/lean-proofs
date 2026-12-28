module

public import Joined.Tree.BalancedSlots
public import Joined.Tree.DesignatedWeightedRoot

@[expose] public section

open Finset Window

namespace WindowTree

/-- Labels in the marked-then-ordinary slot list are assigned
cyclically within one top group. -/
def cyclicRecipientLabels {n slots rows : ℕ} (label : Fin slots ↪ Fin n) (i : Fin rows) : Row n :=
  (univ.filter (fun j : Fin slots => j.val%rows = i.val)).map label

/-- Different recipients in a top group have disjoint prescribed
sets, and their union is exactly the prescribed repeat set. -/
theorem cyclic_recipient_label_partition {n slots rows : ℕ} (label : Fin slots ↪ Fin n) (hr : 0 < rows) :
    Pairwise (fun i j : Fin rows => Disjoint (cyclicRecipientLabels label i) (cyclicRecipientLabels label j)) ∧
      (univ : Finset (Fin rows)).biUnion (cyclicRecipientLabels label) = univ.map label := by
  constructor
  · intro i j hij
    refine (disjoint_map label).mpr (disjoint_left.mpr fun x hx hy => ?_)
    exact hij (Fin.ext ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  · ext x
    simp only [cyclicRecipientLabels,mem_biUnion,mem_univ,true_and,mem_map,mem_filter]
    constructor
    · rintro ⟨_,j,_,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨⟨j.val%rows,Nat.mod_lt _ hr⟩,j,rfl,rfl⟩

/-- Every cyclic recipient has at most one more repeat than the
integer quotient of the slot count by the group size. -/
theorem cyclic_recipient_label_card {n slots rows : ℕ} (label : Fin slots ↪ Fin n) (i : Fin rows) :
    (cyclicRecipientLabels label i).card ≤ slots/rows+1 := by
  unfold cyclicRecipientLabels
  rw [card_map]
  have h : ((univ.filter (fun j : Fin slots => j.val%rows = i.val)).map Fin.valEmbedding) =
      (range slots).filter (fun j => j%rows = i.val) := by
    ext j
    simp only [mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,hi⟩
    · rintro ⟨hj,he⟩
      exact ⟨⟨j,hj⟩,he,rfl⟩
  rw [← card_map (f := Fin.valEmbedding),h]
  exact cyclic_marked_slots slots rows i.val

/-- Every subtree's repeat budget follows by adding the cyclic
recipient bounds. No bound on one part size divided by the other
is used. -/
theorem cyclic_recipient_pool_room {n slots rows g : ℕ} (label : Fin slots ↪ Fin n)
    (S : Finset (Fin rows)) (hg : 4*(slots/rows+1) ≤ g) :
    4*(S.biUnion (cyclicRecipientLabels label)).card ≤ S.card*g := by
  calc
    _ ≤ 4*∑ i ∈ S, (cyclicRecipientLabels label i).card :=
      Nat.mul_le_mul_left _ (card_biUnion_le (s := S) (t := cyclicRecipientLabels label))
    _ = ∑ i ∈ S, 4*(cyclicRecipientLabels label i).card := mul_sum ..
    _ ≤ ∑ _ ∈ S, g := sum_le_sum fun i _ =>
      (Nat.mul_le_mul_left _ (cyclic_recipient_label_card label i)).trans hg
    _ = _ := by simp

end WindowTree
