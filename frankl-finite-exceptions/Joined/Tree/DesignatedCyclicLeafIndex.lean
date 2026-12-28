module

public import Joined.Tree.ActualWeightedDesignatedForest
public import Joined.Tree.DesignatedCyclicIntervals
public import Joined.Tree.DesignatedInitialGroup

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

/-- Enumerate the local recipients of a completed group by their
indices within its top group. -/
def cyclicLocalRecipient {rows start count : ℕ} (h : start+count ≤ rows) : Fin count ↪ Fin rows :=
  ⟨fun i => ⟨start+i.val, by have := i.isLt; omega⟩,fun i j hij => by
    apply Fin.ext
    have he := congrArg Fin.val hij
    change start+i.val = start+j.val at he
    omega⟩

/-- The actual cyclic recipient interval is the disjoint union of
the repeats of the original rows of a completed leaf group. Each
row retains the proportional room bound. -/
theorem actual_cyclic_leaf_recipients {n slots rows start count g : ℕ}
    (label : Fin slots ↪ Fin n) (hr : 0 < rows) (hfit : start+count ≤ rows)
    (hg : 4*(slots/rows+1) ≤ g) :
    let E := cyclicLocalRecipient hfit
    let R (i : Fin count) := cyclicRecipientLabels label (E i)
    cyclicIntervalLabels (rows := rows) label start count = univ.biUnion R ∧
      Pairwise (fun i j => Disjoint (R i) (R j)) ∧ ∀ i, 4*(R i).card ≤ g := by
  intro E R
  have hmap : (univ : Finset (Fin count)).map E = recipientIndexInterval rows start count := by
    ext i
    simp only [recipientIndexInterval,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · rintro ⟨j,rfl⟩
      change start ≤ start+j.val ∧ start+j.val < start+count
      have := j.isLt
      omega
    · intro hi
      refine ⟨⟨i.val-start,by omega⟩,Fin.ext ?_⟩
      change start+(i.val-start) = i.val
      omega
  refine ⟨?_,?_,?_⟩
  · rw [cyclicIntervalLabels,← hmap]
    ext x
    simp only [mem_biUnion,mem_map,mem_univ,true_and,R]
    exact ⟨fun ⟨_,⟨i,rfl⟩,hx⟩ => ⟨i,hx⟩,fun ⟨i,hx⟩ => ⟨E i,⟨i,rfl⟩,hx⟩⟩
  · intro i j hij
    exact (cyclic_recipient_label_partition label hr).1 (fun he => hij (E.injective he))
  · intro i
    have h := cyclic_recipient_label_card (rows := rows) label (E i)
    exact (Nat.mul_le_mul_left 4 h).trans hg

/-- Reading the means of the original rows group by group gives
exactly the mean over the whole consecutive recipient interval. -/
theorem designated_leaf_total_interval (t : MergeShape) (start : ℕ) (f : ℕ → ℝ) :
    designatedLeafTotal (fun j extra => ∑ i ∈ Ico j (j+(extra+1)), f i) start t =
      ∑ i ∈ Ico start (start+t.rows), f i := by
  induction t generalizing start with
  | leaf extra => rfl
  | split l r hl hr =>
    simp only [designatedLeafTotal,hl,hr]
    change (∑ i ∈ Ico start (start+l.rows), f i)+
      (∑ i ∈ Ico (start+l.rows) (start+l.rows+r.rows), f i) = ∑ i ∈ Ico start (start+(l.rows+r.rows)), f i
    have he : Ico start (start+l.rows+r.rows) =
        Ico start (start+l.rows) ∪ Ico (start+l.rows) (start+l.rows+r.rows) := by
      ext i
      simp only [mem_Ico,mem_union]
      omega
    have hd : Disjoint (Ico start (start+l.rows)) (Ico (start+l.rows) (start+l.rows+r.rows)) := by
      apply disjoint_left.mpr
      intro i hi hj
      have hi' := mem_Ico.mp hi
      have hj' := mem_Ico.mp hj
      omega
    rw [← sum_union hd,← he,add_assoc]

end WindowTree
