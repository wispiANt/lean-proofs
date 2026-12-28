module

public import Joined.Tree.DesignatedCyclicLeafIndex
public import Joined.Tree.DesignatedForestBranchMean
public import Joined.Tree.DesignatedNormalizedExperiment

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators Pointwise

namespace WindowTree

/-- A node occupies one consecutive interval in its own top group. -/
def designatedForestFits (t s : MergeShape) (j : ℕ) (v : MergeShape) : Prop :=
  j+v.rows ≤ t.rows ∨ t.rows ≤ j ∧ j+v.rows ≤ t.rows+s.rows

/-- Recipients for an actual node are chosen cyclically within its
own group, with each of the two groups visiting all repeat slots. -/
noncomputable def designatedForestNode {n slots : ℕ} (label : Fin slots ↪ Fin n)
    (t s : MergeShape) (j : ℕ) (v : MergeShape) : Row n :=
  if j < t.rows then cyclicIntervalLabels (rows := t.rows) label j v.rows
  else cyclicIntervalLabels (rows := s.rows) label (j-t.rows) v.rows

/-- The repeats given to an individual row in the actual forest. -/
noncomputable def designatedForestSingle {n slots : ℕ} (label : Fin slots ↪ Fin n)
    (t s : MergeShape) (j : ℕ) : Row n :=
  if ht : j < t.rows then cyclicRecipientLabels label (⟨j,ht⟩ : Fin t.rows)
  else if hs : j-t.rows < s.rows then cyclicRecipientLabels label (⟨j-t.rows,hs⟩ : Fin s.rows)
  else ∅

private theorem forest_shape_positive (t : MergeShape) : 0 < t.rows := by
  induction t with
  | leaf k => exact Nat.succ_pos k
  | split l r hl hr => exact Nat.add_pos_left hl r.rows

theorem designated_forest_fits_root (t s : MergeShape) :
    designatedForestFits t s 0 t ∧ designatedForestFits t s t.rows s := by
  exact ⟨Or.inl (by simp),Or.inr ⟨le_rfl,le_rfl⟩⟩

theorem designated_forest_fits_children (t s : MergeShape) (j : ℕ) (l r : MergeShape)
    (h : designatedForestFits t s j (.split l r)) :
    designatedForestFits t s j l ∧ designatedForestFits t s (j+l.rows) r := by
  simp only [designatedForestFits,MergeShape.rows] at h ⊢
  omega

/-- Exact leaf identities, including each individual recipient and
the per-row outside capacity. -/
theorem designated_forest_leaf_geometry {n slots : ℕ} (label : Fin slots ↪ Fin n)
    (t s : MergeShape) (g j extra : ℕ) (hv : designatedForestFits t s j (.leaf extra))
    (ht : 4*(slots/t.rows+1) ≤ g) (hs : 4*(slots/s.rows+1) ≤ g) :
    let R (i : Fin (extra+1)) := designatedForestSingle label t s (j+i.val)
    (univ.biUnion R = designatedForestNode label t s j (.leaf extra)) ∧
      Pairwise (fun i i' => Disjoint (R i) (R i')) ∧ ∀ i, 4*(R i).card ≤ g := by
  intro R
  rcases hv with hv | ⟨hv,hv'⟩
  · change j+(extra+1) ≤ t.rows at hv
    have hj : j < t.rows := by omega
    have hr := actual_cyclic_leaf_recipients label (forest_shape_positive t) hv ht
    dsimp only at hr
    have he (i : Fin (extra+1)) : R i = cyclicRecipientLabels label (cyclicLocalRecipient hv i) := by
      simp only [R,designatedForestSingle,dif_pos (by have := i.isLt; omega : j+i.val<t.rows)]
      rfl
    rw [show R = _ from funext he]
    unfold designatedForestNode
    rw [if_pos hj]
    exact ⟨hr.1.symm,hr.2⟩
  · have h : j-t.rows+(extra+1) ≤ s.rows := by
      change j+(extra+1) ≤ t.rows+s.rows at hv'
      omega
    have hj : ¬j < t.rows := by omega
    have hr := actual_cyclic_leaf_recipients label (forest_shape_positive s) h hs
    dsimp only at hr
    have he (i : Fin (extra+1)) : R i = cyclicRecipientLabels label (cyclicLocalRecipient h i) := by
      have hh : ¬j+i.val < t.rows := by omega
      have hh' : j+i.val-t.rows < s.rows := by have := i.isLt; omega
      simp only [R,designatedForestSingle,dif_neg hh,dif_pos hh']
      apply congrArg (cyclicRecipientLabels label)
      apply Fin.ext
      change j+i.val-t.rows = j-t.rows+i.val
      omega
    rw [show R = _ from funext he]
    unfold designatedForestNode
    rw [if_neg hj]
    exact ⟨hr.1.symm,hr.2⟩

/-- Actual node slot sets are contained in the repeat labels and
fit within the node's proportional outside capacity. -/
theorem designated_forest_node_geometry {n slots : ℕ} (label : Fin slots ↪ Fin n)
    (t s : MergeShape) (g j : ℕ) (v : MergeShape) (hv : designatedForestFits t s j v)
    (ht : 4*(slots/t.rows+1) ≤ g) (hs : 4*(slots/s.rows+1) ≤ g) :
    designatedForestNode label t s j v ⊆ univ.map label ∧
      4*(designatedForestNode label t s j v).card ≤ v.rows*g := by
  have hsub {a j r : ℕ} : cyclicIntervalLabels (rows := a) label j r ⊆ univ.map label := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  rcases hv with hv | ⟨hv,hv'⟩
  · have hj : j < t.rows := by have := forest_shape_positive v; omega
    simp only [designatedForestNode,hj,ite_true]
    exact ⟨hsub,(cyclic_interval_label_geometry label (forest_shape_positive t) ht).2.2 j v.rows hv⟩
  · simp only [designatedForestNode,not_lt.mpr hv,ite_false]
    exact ⟨hsub,(cyclic_interval_label_geometry label (forest_shape_positive s) hs).2.2
      (j-t.rows) v.rows (by omega)⟩

theorem designated_forest_node_root {n slots g : ℕ} (label : Fin slots ↪ Fin n)
    (t s : MergeShape) (ht : 4*(slots/t.rows+1) ≤ g) (hs : 4*(slots/s.rows+1) ≤ g) :
    designatedForestNode label t s 0 t = univ.map label ∧
      designatedForestNode label t s t.rows s = univ.map label := by
  have hpos := forest_shape_positive t
  simp only [designatedForestNode,hpos,ite_true,lt_irrefl,ite_false,Nat.sub_self]
  exact ⟨(cyclic_interval_label_geometry label hpos ht).1,
    (cyclic_interval_label_geometry label (forest_shape_positive s) hs).1⟩

theorem designated_forest_node_split {n slots g : ℕ} (label : Fin slots ↪ Fin n)
    (t s : MergeShape) (j : ℕ) (l r : MergeShape) (h : designatedForestFits t s j (.split l r))
    (ht : 4*(slots/t.rows+1) ≤ g) (hs : 4*(slots/s.rows+1) ≤ g) :
    Disjoint (designatedForestNode label t s j l) (designatedForestNode label t s (j+l.rows) r) ∧
      designatedForestNode label t s j (.split l r) =
        designatedForestNode label t s j l ∪ designatedForestNode label t s (j+l.rows) r := by
  change j+(l.rows+r.rows) ≤ t.rows ∨ t.rows ≤ j ∧ j+(l.rows+r.rows) ≤ t.rows+s.rows at h
  rcases h with h | ⟨ha,hb⟩
  · have hj' : j+l.rows < t.rows := by have := forest_shape_positive r; omega
    have hj₀ : j < t.rows := by omega
    simpa only [designatedForestNode,hj',hj₀,ite_true,show (.split l r : MergeShape).rows = l.rows+r.rows from rfl] using
      (cyclic_interval_label_geometry label (forest_shape_positive t) ht).2.1 j l.rows r.rows
  · have h₁ : ¬j < t.rows := not_lt.mpr ha
    have h₂ : ¬j+l.rows < t.rows := by omega
    have he : j+l.rows-t.rows = j-t.rows+l.rows := by omega
    simpa only [designatedForestNode,h₁,h₂,ite_false,show (.split l r : MergeShape).rows = l.rows+r.rows from rfl,he] using
      (cyclic_interval_label_geometry label (forest_shape_positive s) hs).2.1 (j-t.rows) l.rows r.rows

theorem designated_forest_node_map {n a slots : ℕ} (label : Fin slots ↪ Fin n)
    (σ : Fin n ↪ Fin a) (t s : MergeShape) (j : ℕ) (v : MergeShape) :
    designatedForestNode (label.trans σ) t s j v = (designatedForestNode label t s j v).map σ := by
  have hm (rows start count : ℕ) :
      cyclicIntervalLabels (rows := rows) (label.trans σ) start count =
        (cyclicIntervalLabels (rows := rows) label start count).map σ := by
    ext x
    change x ∈ (recipientIndexInterval rows start count).biUnion (cyclicRecipientLabels (label.trans σ)) ↔
      x ∈ ((recipientIndexInterval rows start count).biUnion (cyclicRecipientLabels label)).map σ
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨label z,mem_biUnion.mpr ⟨i,hi,mem_map.mpr ⟨z,hz,rfl⟩⟩,rfl⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact mem_biUnion.mpr ⟨i,hi,mem_map.mpr ⟨z,hz,rfl⟩⟩
  unfold designatedForestNode
  split <;> exact hm _ _ _

end WindowTree
