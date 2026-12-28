module

public import Joined.Tree.DesignatedCyclicRecipients

@[expose] public section

open Finset Window

namespace WindowTree

def recipientIndexInterval (rows start count : ℕ) : Finset (Fin rows) :=
  univ.filter (fun i => start ≤ i.val ∧ i.val < start+count)

/-- At a fixed group, a node receives the repeats handed to the
recipients in its interval. The assignment is compatible with the
actual recursive split, including different child sizes. -/
def cyclicIntervalLabels {n slots rows : ℕ} (label : Fin slots ↪ Fin n) (start count : ℕ) : Row n :=
  (recipientIndexInterval rows start count).biUnion (cyclicRecipientLabels label)

private theorem recipientIndexInterval_card (rows start count : ℕ) (h : start+count ≤ rows) :
    (recipientIndexInterval rows start count).card = count := by
  let e : Fin count ↪ Fin rows := ⟨fun i => ⟨start+i.val, by omega⟩,fun i j h => by
    apply Fin.ext
    have hh := congrArg Fin.val h
    change start+i.val = start+j.val at hh
    omega⟩
  have he : (univ : Finset (Fin count)).map e = recipientIndexInterval rows start count := by
    ext i
    simp only [recipientIndexInterval,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · rintro ⟨x,rfl⟩
      change start ≤ start+x.val ∧ start+x.val < start+count
      omega
    · intro hi
      refine ⟨⟨i.val-start,by omega⟩,Fin.ext ?_⟩
      change start+(i.val-start) = i.val
      omega
  rw [← he,card_map,card_univ,Fintype.card_fin]

/-- These are the three geometric facts needed by the completed
forest: the exact top repeat set, disjoint child recipients whose
union gives the parent, and proportional room at every node. -/
theorem cyclic_interval_label_geometry {n slots rows g : ℕ}
    (label : Fin slots ↪ Fin n) (hr : 0 < rows) (hg : 4*(slots/rows+1) ≤ g) :
    cyclicIntervalLabels (rows := rows) label 0 rows = univ.map label ∧
      (∀ start a b, Disjoint (cyclicIntervalLabels (rows := rows) label start a)
          (cyclicIntervalLabels (rows := rows) label (start+a) b) ∧
        cyclicIntervalLabels (rows := rows) label start (a+b) =
          cyclicIntervalLabels (rows := rows) label start a ∪ cyclicIntervalLabels (rows := rows) label (start+a) b) ∧
      (∀ start count, start+count ≤ rows → 4*(cyclicIntervalLabels (rows := rows) label start count).card ≤ count*g) := by
  obtain ⟨hd,hu⟩ := cyclic_recipient_label_partition label hr
  refine ⟨?_,?_,?_⟩
  · unfold cyclicIntervalLabels
    rw [show recipientIndexInterval rows 0 rows = univ by
      ext i
      simp [recipientIndexInterval,i.isLt]]
    exact hu
  · intro start a b
    constructor
    · apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hy
      have he : i ≠ j := by
        intro he
        subst j
        simp only [recipientIndexInterval,mem_filter,mem_univ,true_and] at hi hj
        omega
      exact disjoint_left.mp (hd he) hxi hxj
    · unfold cyclicIntervalLabels
      rw [← union_biUnion]
      congr 1
      ext i
      simp only [recipientIndexInterval,mem_filter,mem_univ,true_and,mem_union]
      omega
  · intro start count h
    unfold cyclicIntervalLabels
    have hroom := cyclic_recipient_pool_room label (recipientIndexInterval rows start count) hg
    rwa [recipientIndexInterval_card rows start count h] at hroom

end WindowTree
