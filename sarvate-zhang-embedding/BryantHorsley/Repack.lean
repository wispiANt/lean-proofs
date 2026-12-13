module

public import BryantHorsley.Basic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley
open BryantHorsley.Graph

universe u v
variable {V : Type u} {X : Type v}

/-- Repacking on the partition U and its complement. -/
structure Repacking [Fintype V] (U : Finset V) (B C : PSTS V) : Prop where
  card_blocks : C.blocks.card = B.blocks.card
  leave_inside : ∀ ⦃x y⦄, x ∈ U → y ∈ U → (C.leave.Adj x y ↔ B.leave.Adj x y)
  blocks_inside : ∀ ⦃t⦄, t ⊆ U → (t ∈ C.blocks ↔ t ∈ B.blocks)
  degree_inside : ∀ ⦃x⦄, x ∈ U → degree C.leave x = degree B.leave x

namespace Repacking
variable [Fintype V] {U : Finset V} {B C D : PSTS V}

protected theorem refl (U : Finset V) (B : PSTS V) : Repacking U B B :=
  ⟨rfl, fun {_ _} _ _ => Iff.rfl, fun {_} _ => Iff.rfl, fun {_} _ => rfl⟩

protected theorem symm (h : Repacking U B C) : Repacking U C B :=
  ⟨h.card_blocks.symm, fun {_ _} hx hy => (h.leave_inside hx hy).symm,
    fun {_} ht => (h.blocks_inside ht).symm, fun {_} hx => (h.degree_inside hx).symm⟩

protected theorem trans (h : Repacking U B C) (k : Repacking U C D) : Repacking U B D :=
  ⟨k.card_blocks.trans h.card_blocks, fun {_ _} hx hy => (k.leave_inside hx hy).trans (h.leave_inside hx hy),
    fun {_} ht => (k.blocks_inside ht).trans (h.blocks_inside ht),
    fun {_} hx => (k.degree_inside hx).trans (h.degree_inside hx)⟩

def embedding (h : Repacking U B C) {A : PSTS X} (e : A.Embedding B)
    (he : ∀ x, e.points x ∈ U) : A.Embedding C :=
  ⟨e.points, fun {_} ht => (h.blocks_inside (fun _ hz => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
    exact he x)).mpr (e.block_mem ht)⟩

theorem induced_leave (h : Repacking U B C) : induced C.leave U = induced B.leave U := by
  ext x y
  exact h.leave_inside x.property y.property

theorem neighbors_inside (h : Repacking U B C) {x : V} (hx : x ∈ U) :
    neighborsWithin C.leave U x = neighborsWithin B.leave U x := by
  ext y
  simp only [mem_neighborsWithin]
  exact and_congr_right (fun hy => h.leave_inside hx hy)

theorem card_through (h : Repacking U B C) {x : V} (hx : x ∈ U) :
    (C.through x).card = (B.through x).card := by
  have hb := B.leave_degree_add x
  have hc := C.leave_degree_add x
  rw [h.degree_inside hx] at hc
  omega

theorem degree_cross (h : Repacking U B C) {x : V} (hx : x ∈ U) :
    degree (cross C.leave U) x = degree (cross B.leave U) x := by
  have hb := within_add_cross B.leave hx
  have hc := within_add_cross C.leave hx
  rw [h.neighbors_inside hx, h.degree_inside hx] at hc
  omega

theorem edge_counts (h : Repacking U B C) :
    (by classical exact edgeCount (induced C.leave Uᶜ) = edgeCount (induced B.leave Uᶜ)) ∧
    edgeCount (induced C.leave U) = edgeCount (induced B.leave U) ∧
    edgeCount (cross C.leave U) = edgeCount (cross B.leave U) := by
  classical
  have hi := congrArg edgeCount h.induced_leave
  have hx : edgeCount (cross C.leave U) = edgeCount (cross B.leave U) := by
    rw [cross_count, cross_count]
    exact Finset.sum_congr rfl (fun _ hx => h.degree_cross hx)
  have hb := B.leave_edge_add
  have hc := C.leave_edge_add
  have hB := edge_split B.leave U
  have hC := edge_split C.leave U
  simp only [h.card_blocks] at hc
  refine ⟨?_, hi, hx⟩
  omega

end Repacking

namespace PSTS

noncomputable def incidentOfType (B : PSTS V) (U : Finset V) (x : V) (i : ℕ) : Finset (Finset V) := by
  classical exact (B.blocksOfType U i).filter (fun t => x ∈ t)

@[simp] theorem mem_incidentOfType {B : PSTS V} {U t : Finset V} {x : V} {i : ℕ} :
    t ∈ B.incidentOfType U x i ↔ t ∈ B.blocks ∧ x ∈ t ∧ blockType U t = i := by
  classical simp only [incidentOfType, Finset.mem_filter, mem_blocksOfType]; tauto

private theorem incidentOfType_eq_filter (B : PSTS V) (U : Finset V) (x : V) (i : ℕ) :
    B.incidentOfType U x i = (by classical exact (B.through x).filter (fun t => blockType U t = i)) := by
  classical ext t; simp [and_assoc]

private theorem positive_type {B : PSTS V} {U t : Finset V} {x : V} (hx : x ∈ U) (ht : t ∈ B.through x) :
    0 < blockType U t := by
  classical
  exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨(mem_through.mp ht).2, hx⟩⟩

private theorem inner_used_count (B : PSTS V) (U : Finset V) {x : V} (hx : x ∈ U) :
    (neighborsWithin B.used U x).card = (B.incidentOfType U x 2).card + 2 * (B.incidentOfType U x 3).card := by
  classical
  rw [card_used_neighbors]
  have heal (t : Finset V) (ht : t ∈ B.through x) :
      (t.erase x ∩ U).card = (if blockType U t = 2 then 1 else 0) + (if blockType U t = 3 then 2 else 0) := by
    have he : t.erase x ∩ U = (t ∩ U).erase x := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    rw [he]
    have hh := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨(mem_through.mp ht).2, hx⟩)
    change ((t ∩ U).erase x).card + 1 = blockType U t at hh
    have hlo := positive_type hx ht
    have hhi := B.type_le (U := U) (mem_through.mp ht).1
    split <;> split <;> omega
  rw [Finset.sum_congr rfl heal, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp [incidentOfType_eq_filter, mul_comm]

private theorem through_count_of_types (B : PSTS V) (U : Finset V) {x : V} (hx : x ∈ U) :
    (B.through x).card = (B.incidentOfType U x 1).card + (B.incidentOfType U x 2).card +
      (B.incidentOfType U x 3).card := by
  classical
  have hm : ((B.through x : Finset _) : Set _).MapsTo (blockType U) (Finset.range 4 : Finset ℕ) := by
    intro t ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (B.type_le (mem_through.mp ht).1))
  have hz : (B.through x).filter (fun t => blockType U t = 0) = ∅ := by
    ext t
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => (Nat.ne_of_gt (positive_type hx h.1)) h.2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  simp [Finset.sum_range_succ, hz, incidentOfType_eq_filter]

private theorem count_at_type (B : PSTS V) (U : Finset V) (i : ℕ) :
    (∑ x ∈ U, (B.incidentOfType U x i).card) = i * (B.blocksOfType U i).card := by
  classical
  have h := sum_incidence U (B.blocksOfType U i)
  rw [Finset.sum_const_nat (s := B.blocksOfType U i) (f := blockType U) (m := i) (fun t ht => (mem_blocksOfType.mp ht).2)] at h
  simpa [incidentOfType, mul_comm] using h

end PSTS

namespace Repacking
open PSTS
variable [Fintype V] {U : Finset V} {B C : PSTS V}

theorem card_incident_type (h : Repacking U B C) {x : V} (hx : x ∈ U) (i : ℕ) :
    (C.incidentOfType U x i).card = (B.incidentOfType U x i).card := by
  classical
  have h3 : C.incidentOfType U x 3 = B.incidentOfType U x 3 := by
    ext t
    simp only [mem_incidentOfType]
    constructor
    · rintro ⟨ht, hxt, htype⟩
      exact ⟨(h.blocks_inside ((type_three ht).mp htype)).mp ht, hxt, htype⟩
    · rintro ⟨ht, hxt, htype⟩
      exact ⟨(h.blocks_inside ((type_three ht).mp htype)).mpr ht, hxt, htype⟩
  have he : (neighborsWithin C.used U x).card = (neighborsWithin B.used U x).card := by
    have hc := C.degree_partition U x
    have hb := B.degree_partition U x
    rw [h.neighbors_inside hx] at hc
    omega
  rw [inner_used_count _ _ hx, inner_used_count _ _ hx, h3] at he
  have h2 : (C.incidentOfType U x 2).card = (B.incidentOfType U x 2).card := by omega
  have h1 : (C.incidentOfType U x 1).card = (B.incidentOfType U x 1).card := by
    have ht := h.card_through hx
    rw [through_count_of_types _ _ hx, through_count_of_types _ _ hx, h3, h2] at ht
    omega
  by_cases hi1 : i = 1
  · subst i; exact h1
  by_cases hi2 : i = 2
  · subst i; exact h2
  by_cases hi3 : i = 3
  · subst i; rw [h3]
  have hz (D : PSTS V) : D.incidentOfType U x i = ∅ := by
    ext t
    simp only [mem_incidentOfType, Finset.notMem_empty, iff_false]
    rintro ⟨ht, hxt, heq⟩
    have hp := positive_type hx (mem_through.mpr ⟨ht, hxt⟩)
    have hl := D.type_le (U := U) ht
    omega
  rw [hz B, hz C]

theorem card_block_type (h : Repacking U B C) (i : ℕ) :
    (C.blocksOfType U i).card = (B.blocksOfType U i).card := by
  classical
  have hpos (j : ℕ) (hj : 0 < j) : (C.blocksOfType U j).card = (B.blocksOfType U j).card := by
    have hs := Finset.sum_congr (s₁ := U) rfl (fun _ hx => h.card_incident_type hx j)
    rw [count_at_type, count_at_type] at hs
    exact Nat.eq_of_mul_eq_mul_left hj hs
  by_cases hi : i = 0
  · subst i
    have htotal (D : PSTS V) : D.blocks.card = ∑ j ∈ Finset.range 4, (D.blocksOfType U j).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (D.type_le ht)))
    have hh := h.card_blocks
    rw [htotal, htotal] at hh
    simpa [Finset.sum_range_succ, hpos 1 (by decide), hpos 2 (by decide), hpos 3 (by decide)] using hh
  · exact hpos i (Nat.pos_of_ne_zero hi)

end Repacking

namespace PSTS
variable {B : PSTS V} {a b : V} {S : Set V}

/-- A switch region is closed under traversing edges colored a or b outside the two colors.
The common block on a and b, if present, cannot be changed by their transposition. -/
def SwitchClosed (B : PSTS V) (a b : V) (S : Set V) : Prop :=
  ∀ ⦃t x y⦄, t ∈ B.blocks → (a ∈ t ∨ b ∈ t) → x ∈ t → y ∈ t →
    x ≠ a → x ≠ b → y ≠ a → y ≠ b → (x ∈ S ↔ y ∈ S)

noncomputable def switchPerm (a b : V) : Equiv.Perm V := by classical exact Equiv.swap a b

@[simp] theorem switchPerm_apply_apply (a b x : V) : switchPerm a b (switchPerm a b x) = x := by
  classical simp [switchPerm]

@[simp] theorem switchPerm_left (a b : V) : switchPerm a b a = b := by classical simp [switchPerm]
@[simp] theorem switchPerm_right (a b : V) : switchPerm a b b = a := by classical simp [switchPerm]

theorem switchPerm_fixed {x : V} (ha : x ≠ a) (hb : x ≠ b) : switchPerm a b x = x := by
  classical exact Equiv.swap_apply_of_ne_of_ne ha hb

theorem mem_map_switchPerm {t : Finset V} {x : V} :
    x ∈ t.map (switchPerm a b).toEmbedding ↔ switchPerm a b x ∈ t := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa using hy
  · intro hx
    exact Finset.mem_map.mpr ⟨_, hx, switchPerm_apply_apply a b x⟩

private def Moves (a b : V) (S : Set V) (t : Finset V) : Prop :=
  ∃ x ∈ t, x ≠ a ∧ x ≠ b ∧ x ∈ S

noncomputable def switchBlock (a b : V) (S : Set V) (t : Finset V) : Finset V := by
  classical exact if Moves a b S t then t.map (switchPerm a b).toEmbedding else t

theorem mem_switchBlock_outside {x : V} {t : Finset V} (ha : x ≠ a) (hb : x ≠ b) :
    x ∈ switchBlock a b S t ↔ x ∈ t := by
  classical
  unfold switchBlock
  split
  · rw [mem_map_switchPerm, switchPerm_fixed ha hb]
  · rfl

@[simp] theorem switchBlock_card (a b : V) (S : Set V) (t : Finset V) :
    (switchBlock a b S t).card = t.card := by
  classical unfold switchBlock; split <;> simp

private theorem switchBlock_involutive (a b : V) (S : Set V) :
    Function.Involutive (switchBlock a b S) := by
  classical
  intro t
  have hm : Moves a b S (switchBlock a b S t) ↔ Moves a b S t := by
    constructor <;> rintro ⟨x, hx, ha, hb, hs⟩
    · exact ⟨x, (mem_switchBlock_outside ha hb).mp hx, ha, hb, hs⟩
    · exact ⟨x, (mem_switchBlock_outside ha hb).mpr hx, ha, hb, hs⟩
  by_cases h : Moves a b S t
  · have he : switchBlock a b S t = t.map (switchPerm a b).toEmbedding := by
      unfold switchBlock; exact ite_eq_left h
    have he' : switchBlock a b S (switchBlock a b S t) =
        (switchBlock a b S t).map (switchPerm a b).toEmbedding := ite_eq_left (hm.mpr h)
    change switchBlock a b S (switchBlock a b S t) = t
    rw [he', he]
    ext x
    simp only [mem_map_switchPerm, switchPerm_apply_apply]
  · have he : switchBlock a b S t = t := by
      unfold switchBlock; exact ite_eq_right h
    rw [he, he]

private theorem switchBlock_eq_at (hS : B.SwitchClosed a b S) {t : Finset V}
    (ht : t ∈ B.blocks) {x : V} (hx : x ∈ t) (ha : x ≠ a) (hb : x ≠ b) :
    switchBlock a b S t = (by classical exact if x ∈ S then t.map (switchPerm a b).toEmbedding else t) := by
  classical
  by_cases hs : x ∈ S
  · rw [ite_eq_left hs, switchBlock, ite_eq_left ⟨x, hx, ha, hb, hs⟩]
  rw [ite_eq_right hs, switchBlock]
  split
  next hm =>
    have hnone : ¬ (a ∈ t ∨ b ∈ t) := by
      rintro hc
      obtain ⟨y, hy, hya, hyb, hys⟩ := hm
      exact hs ((hS ht hc hx hy ha hb hya hyb).mpr hys)
    ext y
    rw [mem_map_switchPerm]
    by_cases hya : y = a
    · subst y; simpa using (show b ∈ t ↔ a ∈ t by tauto)
    by_cases hyb : y = b
    · subst y; simpa using (show a ∈ t ↔ b ∈ t by tauto)
    rw [switchPerm_fixed hya hyb]
  next => rfl

private noncomputable def atPerm (a b : V) (S : Set V) (x : V) : Equiv.Perm V := by
  classical exact if x ∈ S then switchPerm a b else Equiv.refl V

private theorem atPerm_apply_apply (x y : V) : atPerm a b S x (atPerm a b S x y) = y := by
  classical unfold atPerm; split <;> simp

private theorem atPerm_fixed {x : V} (ha : x ≠ a) (hb : x ≠ b) : atPerm a b S x x = x := by
  classical unfold atPerm; split <;> simp [switchPerm_fixed ha hb]

private theorem mem_switchBlock_at (hS : B.SwitchClosed a b S) {t : Finset V}
    (ht : t ∈ B.blocks) {x : V} (hx : x ∈ t) (ha : x ≠ a) (hb : x ≠ b) (y : V) :
    y ∈ switchBlock a b S t ↔ atPerm a b S x y ∈ t := by
  classical
  rw [switchBlock_eq_at hS ht hx ha hb, atPerm]
  split
  · exact mem_map_switchPerm
  · rfl

private theorem mem_both_switchBlock {t : Finset V} :
    a ∈ switchBlock a b S t ∧ b ∈ switchBlock a b S t ↔ a ∈ t ∧ b ∈ t := by
  classical
  unfold switchBlock
  split
  · simp only [mem_map_switchPerm, switchPerm_left, switchPerm_right, and_comm]
  · rfl

/-- Switch all two-color components in the selected region, leaving other blocks unchanged. -/
noncomputable def switch (B : PSTS V) (a b : V) (S : Set V) (hS : B.SwitchClosed a b S) : PSTS V := by
  classical
  refine ⟨B.blocks.image (switchBlock a b S), ?_, ?_⟩
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    simpa using B.triple hr
  · intro s t x y hs ht hxy hxs hys hxt hyt
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
    congr 1
    have aux (p q : V) (hpq : p ≠ q) (hpa : p ≠ a) (hpb : p ≠ b)
        (hps : p ∈ switchBlock a b S s') (hpt : p ∈ switchBlock a b S t')
        (hqs : q ∈ switchBlock a b S s') (hqt : q ∈ switchBlock a b S t') : s' = t' := by
      have hps' := (mem_switchBlock_outside hpa hpb).mp hps
      have hpt' := (mem_switchBlock_outside hpa hpb).mp hpt
      apply B.pair_unique hs' ht' (x := p) (y := atPerm a b S p q) _ hps' _ hpt' _
      · intro he
        apply hpq
        apply (atPerm a b S p).injective
        rwa [atPerm_fixed hpa hpb]
      · exact (mem_switchBlock_at hS hs' hps' hpa hpb q).mp hqs
      · exact (mem_switchBlock_at hS ht' hpt' hpa hpb q).mp hqt
    by_cases hx : x ≠ a ∧ x ≠ b
    · exact aux x y hxy hx.1 hx.2 hxs hxt hys hyt
    by_cases hy : y ≠ a ∧ y ≠ b
    · exact aux y x hxy.symm hy.1 hy.2 hys hyt hxs hxt
    have hx' : x = a ∨ x = b := by tauto
    have hy' : y = a ∨ y = b := by tauto
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hxy rfl).elim
    · have hsp := mem_both_switchBlock.mp ⟨hxs, hys⟩
      have htp := mem_both_switchBlock.mp ⟨hxt, hyt⟩
      exact B.pair_unique hs' ht' hxy hsp.1 hsp.2 htp.1 htp.2
    · have hsp := mem_both_switchBlock.mp ⟨hys, hxs⟩
      have htp := mem_both_switchBlock.mp ⟨hyt, hxt⟩
      exact B.pair_unique hs' ht' hxy hsp.2 hsp.1 htp.2 htp.1
    · exact (hxy rfl).elim

theorem switch_card (hS : B.SwitchClosed a b S) : (B.switch a b S hS).blocks.card = B.blocks.card := by
  classical exact Finset.card_image_of_injective _ (switchBlock_involutive a b S).injective

theorem switch_covered_outside (hS : B.SwitchClosed a b S) {x : V} (ha : x ≠ a) (hb : x ≠ b)
    (y : V) : (B.switch a b S hS).Covered x y ↔ B.Covered x (atPerm a b S x y) := by
  classical
  constructor
  · rintro ⟨t, ht, hx, hy⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    have hx' := (mem_switchBlock_outside ha hb).mp hx
    exact ⟨r, hr, hx', (mem_switchBlock_at hS hr hx' ha hb y).mp hy⟩
  · rintro ⟨t, ht, hx, hy⟩
    exact ⟨_, Finset.mem_image_of_mem _ ht, (mem_switchBlock_outside ha hb).mpr hx,
      (mem_switchBlock_at hS ht hx ha hb y).mpr hy⟩

/-- At any point other than the colors, a switch either fixes its leave row or
exchanges the two color entries. This includes the isolated-vertex case. -/
theorem switch_leave_outside (hS : B.SwitchClosed a b S) {x : V} (ha : x ≠ a) (hb : x ≠ b)
    (y : V) : (B.switch a b S hS).leave.Adj x y ↔
      (by classical exact if x ∈ S then B.leave.Adj x (switchPerm a b y) else B.leave.Adj x y) := by
  classical
  have he : (x ≠ y) ↔ (x ≠ atPerm a b S x y) := by
    rw [← (atPerm a b S x).injective.ne_iff, atPerm_fixed ha hb]
  simp only [leave_adj, switch_covered_outside hS ha hb, he]
  unfold atPerm
  split <;> simp

theorem switch_covered_colors (hS : B.SwitchClosed a b S) :
    (B.switch a b S hS).Covered a b ↔ B.Covered a b := by
  classical
  constructor
  · rintro ⟨t, ht, ha, hb⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨r, hr, mem_both_switchBlock.mp ⟨ha, hb⟩⟩
  · rintro ⟨t, ht, ha, hb⟩
    exact ⟨_, Finset.mem_image_of_mem _ ht, mem_both_switchBlock.mpr ⟨ha, hb⟩⟩

theorem switch_degree_outside [Fintype V] (hS : B.SwitchClosed a b S) {x : V}
    (ha : x ≠ a) (hb : x ≠ b) : degree (B.switch a b S hS).leave x = degree B.leave x := by
  classical
  have h : neighborsWithin (B.switch a b S hS).leave Finset.univ x =
      (neighborsWithin B.leave Finset.univ x).map (atPerm a b S x).toEmbedding := by
    ext y
    simp only [mem_neighborsWithin, Finset.mem_univ, true_and, Finset.mem_map]
    have he : (∃ z, B.leave.Adj x z ∧ atPerm a b S x z = y) ↔
        B.leave.Adj x (atPerm a b S x y) := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        rwa [atPerm_apply_apply]
      · intro hy
        exact ⟨_, hy, atPerm_apply_apply x y⟩
    change _ ↔ ∃ z, B.leave.Adj x z ∧ atPerm a b S x z = y
    rw [he, switch_leave_outside hS ha hb, atPerm]
    split <;> simp
  simp [degree, h]

private theorem switchBlock_eq_of_inside {U t : Finset V} (ha : a ∉ U) (hb : b ∉ U)
    (ht : t ⊆ U) : switchBlock a b S t = t := by
  classical
  unfold switchBlock
  split
  · ext x
    rw [mem_map_switchPerm]
    by_cases hxa : x = a
    · subst x; simp [show a ∉ t from fun h => ha (ht h), show b ∉ t from fun h => hb (ht h)]
    by_cases hxb : x = b
    · subst x; simp [show a ∉ t from fun h => ha (ht h), show b ∉ t from fun h => hb (ht h)]
    rw [switchPerm_fixed hxa hxb]
  · rfl

theorem switch_repacking [Fintype V] {U : Finset V} (ha : a ∉ U) (hb : b ∉ U)
    (hS : B.SwitchClosed a b S) : Repacking U B (B.switch a b S hS) := by
  classical
  refine ⟨switch_card hS, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hxa : x ≠ a := fun e => ha (e ▸ hx)
    have hxb : x ≠ b := fun e => hb (e ▸ hx)
    have hya : y ≠ a := fun e => ha (e ▸ hy)
    have hyb : y ≠ b := fun e => hb (e ▸ hy)
    rw [switch_leave_outside hS hxa hxb, switchPerm_fixed hya hyb]
    simp
  · intro t ht
    have hf : switchBlock a b S t = t := switchBlock_eq_of_inside ha hb ht
    change t ∈ B.blocks.image (switchBlock a b S) ↔ t ∈ B.blocks
    constructor
    · intro h
      obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
      have e : s = t := (switchBlock_involutive a b S).injective (he.trans hf.symm)
      exact e ▸ hs
    · intro h
      exact Finset.mem_image.mpr ⟨t, h, hf⟩
  · intro x hx
    exact switch_degree_outside hS (fun e => ha (e ▸ hx)) (fun e => hb (e ▸ hx))

theorem color_comm (B : PSTS V) (x y c : V) : B.HasColor x y c ↔ B.HasColor y x c := by
  classical
  unfold HasColor
  rw [Finset.insert_comm x y]
  tauto

/-- The two matchings outside the color vertices. A common block through both
colors contributes no edge; this avoids a degenerate path with color endpoints. -/
def alternatingGraph (B : PSTS V) (a b : V) : SimpleGraph V where
  Adj x y := x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ (B.HasColor x y a ∨ B.HasColor x y b)
  symm := ⟨fun x y h => by
    rw [B.color_comm x y a, B.color_comm x y b] at h
    tauto⟩
  loopless := ⟨fun _ h => h.2.2.2.2.elim (fun h => h.1 rfl) (fun h => h.1 rfl)⟩

theorem alternating_closed (B : PSTS V) (a b s : V) :
    B.SwitchClosed a b (fun x => (B.alternatingGraph a b).Reachable s x) := by
  classical
  intro t x y ht hc hx hy hxa hxb hya hyb
  by_cases hxy : x = y
  · subst y; rfl
  have hh : (B.alternatingGraph a b).Adj x y := by
    refine ⟨hxa, hxb, hya, hyb, ?_⟩
    rcases hc with hc | hc
    · exact Or.inl ⟨hxy, hxa, hya, B.eq_triple ht hxy hxa hya hx hy hc ▸ ht⟩
    · exact Or.inr ⟨hxy, hxb, hyb, B.eq_triple ht hxy hxb hyb hx hy hc ▸ ht⟩
  exact ⟨fun h => h.trans hh.reachable, fun h => h.trans hh.symm.reachable⟩

/-- Switch the component emanating from s. At a missing-color point this
component is a path (a singleton is allowed). -/
noncomputable def switchFrom (B : PSTS V) (a b s : V) : PSTS V :=
  B.switch a b (fun x => (B.alternatingGraph a b).Reachable s x) (B.alternating_closed a b s)

theorem switchFrom_repacking [Fintype V] {U : Finset V} (ha : a ∉ U) (hb : b ∉ U) (s : V) :
    Repacking U B (B.switchFrom a b s) := switch_repacking ha hb _

private theorem color_covers (h : B.HasColor x y a) : B.Covered x a := by
  classical exact ⟨_, h.2.2.2, by simp, by simp⟩

private theorem color_of_cover {x c : V} (hx : x ≠ c) (h : B.Covered x c) : ∃ y, B.HasColor x y c := by
  classical
  obtain ⟨t, ht, hxt, hct⟩ := h
  obtain ⟨y, hyt, hyx, hyc⟩ := B.exists_third ht hx
  exact ⟨y, hyx.symm, hx, hyc, B.eq_triple ht hyx.symm hx hyc hxt hyt hct ▸ ht⟩

private theorem color_conflict {x y a b : V} (h : B.HasColor x y a) (hyb : y ≠ b)
    (h' : B.HasColor x a b) : False := by
  have hc : B.HasColor x b a := by
    classical
    exact ⟨h'.2.1, h'.1, h'.2.2.1.symm, by
      rw [Finset.pair_comm b a]
      exact h'.2.2.2⟩
  exact hyb (B.color_proper h hc)

private noncomputable def colorNeighbors [Fintype V] (B : PSTS V) (a b x c : V) : Finset V := by
  classical exact Finset.univ.filter (fun y => y ≠ a ∧ y ≠ b ∧ B.HasColor x y c)

private theorem mem_colorNeighbors [Fintype V] {x y c : V} :
    y ∈ B.colorNeighbors a b x c ↔ y ≠ a ∧ y ≠ b ∧ B.HasColor x y c := by
  classical simp [colorNeighbors]

private theorem card_colorNeighbors_le [Fintype V] (B : PSTS V) (a b x c : V) :
    (B.colorNeighbors a b x c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro y hy z hz
  exact B.color_proper (mem_colorNeighbors.mp hy).2.2 (mem_colorNeighbors.mp hz).2.2

private theorem alt_degree_eq [Fintype V] (hab : a ≠ b) {x : V} (ha : x ≠ a) (hb : x ≠ b) :
    degree (B.alternatingGraph a b) x = (B.colorNeighbors a b x a).card + (B.colorNeighbors a b x b).card := by
  classical
  unfold degree
  have he : neighborsWithin (B.alternatingGraph a b) Finset.univ x =
      B.colorNeighbors a b x a ∪ B.colorNeighbors a b x b := by
    ext y
    simp only [mem_neighborsWithin, Finset.mem_univ, true_and, Finset.mem_union, mem_colorNeighbors,
      alternatingGraph]
    tauto
  rw [he, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact hab (B.color_unique (mem_colorNeighbors.mp hy).2.2 (mem_colorNeighbors.mp hy').2.2)

theorem alt_degree_le [Fintype V] (hab : a ≠ b) (x : V) : degree (B.alternatingGraph a b) x ≤ 2 := by
  classical
  by_cases hx : x ≠ a ∧ x ≠ b
  · rw [alt_degree_eq hab hx.1 hx.2]
    have h₁ := B.card_colorNeighbors_le a b x a
    have h₂ := B.card_colorNeighbors_le a b x b
    omega
  · have hz : neighborsWithin (B.alternatingGraph a b) Finset.univ x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hh := (mem_neighborsWithin.mp hy).2
      exact hx ⟨hh.1, hh.2.1⟩
    simp [degree, hz]

theorem alt_endpoint [Fintype V] (hab : a ≠ b) {x : V} (ha : x ≠ a) (hb : x ≠ b) :
    degree (B.alternatingGraph a b) x = 1 ↔ (B.leave.Adj x a ↔ ¬ B.leave.Adj x b) := by
  rw [alt_degree_eq hab ha hb]
  have main {c d : V} (hxc : x ≠ c) (_hxd : x ≠ d)
      (hc : B.Covered x c) (hd : ¬ B.Covered x d) :
      (B.colorNeighbors c d x c).card = 1 ∧ (B.colorNeighbors c d x d).card = 0 := by
    obtain ⟨y, hy⟩ := color_of_cover hxc hc
    have hyd : y ≠ d := by
      intro h; subst y
      classical exact hd ⟨_, hy.2.2.2, by simp, by simp⟩
    have hp := Finset.card_pos.mpr ⟨_, mem_colorNeighbors.mpr ⟨hy.2.2.1, hyd, hy⟩⟩
    have hle := B.card_colorNeighbors_le c d x c
    have hz : (B.colorNeighbors c d x d).card = 0 := Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr (fun _ hy' => hd (color_covers (mem_colorNeighbors.mp hy').2.2)))
    exact ⟨by omega, hz⟩
  have swap (c : V) : B.colorNeighbors b a x c = B.colorNeighbors a b x c := by
    ext y
    simp only [mem_colorNeighbors]
    tauto
  have hla : B.leave.Adj x a ↔ ¬ B.Covered x a := ⟨And.right, fun h => ⟨ha, h⟩⟩
  have hlb : B.leave.Adj x b ↔ ¬ B.Covered x b := ⟨And.right, fun h => ⟨hb, h⟩⟩
  rw [hla, hlb, not_not]
  by_cases hca : B.Covered x a <;> by_cases hcb : B.Covered x b
  · simp only [hca, hcb, not_true_eq_false, iff_true, iff_false]
    intro h
    have aux {c d : V} (hxd : x ≠ d) (hd : B.Covered x d)
        (hn : (B.colorNeighbors c d x c).card ≠ 0) : (B.colorNeighbors c d x d).card ≠ 0 := by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨_, hyd, hycol⟩ := mem_colorNeighbors.mp hy
      obtain ⟨z, hz⟩ := color_of_cover hxd hd
      have hzc : z ≠ c := fun e => color_conflict hycol hyd (e ▸ hz)
      exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨_, mem_colorNeighbors.mpr ⟨hzc, hz.2.2.1, hz⟩⟩)
    by_cases h₁ : (B.colorNeighbors a b x a).card = 0
    · have h₂ : (B.colorNeighbors b a x b).card ≠ 0 := by rw [swap]; omega
      have hh := aux ha hca h₂
      rw [swap] at hh
      contradiction
    · have hh := aux hb hcb h₁
      omega
  · obtain ⟨h₁, h₂⟩ := main ha hb hca hcb
    simp [hca, hcb, h₁, h₂]
  · obtain ⟨h₁, h₂⟩ := main hb ha hcb hca
    rw [swap] at h₁ h₂
    simp [hca, hcb, h₁, h₂]
  · have hz (c : V) (hc : ¬ B.Covered x c) : (B.colorNeighbors a b x c).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        (fun _ hy => hc (color_covers (mem_colorNeighbors.mp hy).2.2)))
    simp [hca, hcb, hz a hca, hz b hcb]

private theorem component_endpoints [Fintype V] (G : SimpleGraph V)
    (hle : ∀ x, degree G x ≤ 2) {s : V} (hs : degree G s = 1) :
    ∃ t, t ≠ s ∧ ∀ x, (G.Reachable s x ∧ degree G x = 1) ↔ x = s ∨ x = t := by
  classical
  let C := G.connectedComponentMk s
  let H := C.toSimpleGraph
  let : Fintype C := inferInstanceAs (Fintype C.supp)
  have ms : s ∈ C.supp := rfl
  let s' : C := ⟨s, ms⟩
  have hdeg (x : C) : H.degree x = degree G x.val := by
    have hsub : G.neighborSet x.val ⊆ C.supp := by
      intro y hxy
      exact (C.mem_supp_congr_adj hxy).mp x.property
    calc
      H.degree x = G.degree x.val := SimpleGraph.degree_induce_of_neighborSet_subset hsub
      _ = _ := by simp [degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, neighborsWithin]
  let E : Finset C := Finset.univ.filter (fun x => H.degree x = 1)
  have memE (x : C) : x ∈ E ↔ H.degree x = 1 := by simp [E]
  have hsum : (∑ x, H.degree x) + E.card ≤ 2 * Fintype.card C := by
    have hc : E.card = ∑ x : C, if H.degree x = 1 then 1 else 0 := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_filter ..
    rw [hc, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _x : C, (2 : ℕ) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        have hx := hle x.val
        rw [← hdeg] at hx
        split <;> omega
      _ = _ := by simp [mul_comm]
  have hconn := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hconn
  change Fintype.card C ≤ H.edgeFinset.card + 1 at hconn
  rw [H.sum_degrees_eq_twice_card_edges] at hsum
  have hE : Even E.card := by
    have he : Finset.univ.filter (fun x : C => Odd (H.degree x)) = E := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, memE]
      have hh := hle x.val
      rw [← hdeg] at hh
      rw [Nat.odd_iff]
      omega
    simpa only [he] using H.even_card_odd_degree_vertices
  have hmem : s' ∈ E := (memE s').mpr ((hdeg s').trans hs)
  have hp := Finset.card_pos.mpr ⟨s', hmem⟩
  have htwo : E.card = 2 := by obtain ⟨k, hk⟩ := hE; omega
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp htwo
  have hm : s' = p ∨ s' = q := by simpa [he] using hmem
  have hre (x : V) : x ∈ C.supp ↔ G.Reachable s x := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have aux (r : C) (hr : r ≠ s') (er : ∀ z : C, z ∈ E ↔ z = s' ∨ z = r) :
      ∃ t, t ≠ s ∧ ∀ x, (G.Reachable s x ∧ degree G x = 1) ↔ x = s ∨ x = t := by
    refine ⟨r.val, fun h => hr (Subtype.ext h), fun x => ?_⟩
    constructor
    · rintro ⟨hx, hd⟩
      let z : C := ⟨x, (hre x).mpr hx⟩
      rcases (er z).mp ((memE z).mpr ((hdeg z).trans hd)) with hh | hh
      · exact Or.inl (congrArg Subtype.val hh)
      · exact Or.inr (congrArg Subtype.val hh)
    · rintro (rfl | rfl)
      · exact ⟨SimpleGraph.Reachable.refl _, hs⟩
      · exact ⟨(hre _).mp r.property, (hdeg r).symm.trans ((memE r).mp ((er r).mpr (Or.inr rfl)))⟩
  rcases hm with hm | hm
  · exact aux q (fun e => hpq (hm.symm.trans e.symm)) (by intro z; simp [he, hm])
  · exact aux p (fun e => hpq (e.trans hm)) (by intro z; simp [he, hm, or_comm])

theorem switchFrom_leave_outside {s x y : V} (ha : x ≠ a) (hb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    (B.switchFrom a b s).leave.Adj x y ↔ B.leave.Adj x y := by
  classical
  have h := switch_leave_outside (B.alternating_closed a b s) ha hb y
  change (B.switchFrom a b s).leave.Adj x y ↔
    (@ite Prop ((B.alternatingGraph a b).Reachable s x) (Classical.propDecidable _)
      (B.leave.Adj x (switchPerm a b y)) (B.leave.Adj x y)) at h
  simpa [switchPerm_fixed hya hyb] using h

theorem switchFrom_leave_colors (s : V) :
    (B.switchFrom a b s).leave.Adj a b ↔ B.leave.Adj a b := by
  exact and_congr_right (fun _ => not_congr (switch_covered_colors (B.alternating_closed a b s)))

/-- At a nontrivial endpoint, the only changed entries are the two color
entries at the starting point and at the unique other endpoint. -/
theorem switchFrom_endpoint_rule [Fintype V] (hab : a ≠ b) {s : V} (hsa : s ≠ a) (hsb : s ≠ b)
    (hs : B.leave.Adj s a) (hs' : ¬ B.leave.Adj s b) :
    ∃ t, t ≠ s ∧ t ≠ a ∧ t ≠ b ∧ (B.leave.Adj t a ↔ ¬ B.leave.Adj t b) ∧
      (∀ x, ((B.alternatingGraph a b).Reachable s x ∧
        degree (B.alternatingGraph a b) x = 1) ↔ x = s ∨ x = t) ∧
      ∀ x y, x ≠ a → x ≠ b →
        ((B.switchFrom a b s).leave.Adj x y ↔ (by
          classical exact if x = s ∨ x = t then B.leave.Adj x (switchPerm a b y) else B.leave.Adj x y)) := by
  classical
  let G := B.alternatingGraph a b
  have hd : degree G s = 1 := (alt_endpoint hab hsa hsb).mpr ⟨fun _ => hs', fun _ => hs⟩
  obtain ⟨t, hts, ht⟩ := component_endpoints G (alt_degree_le hab) hd
  have hdt := (ht t).mpr (Or.inr rfl)
  have hta : t ≠ a := by
    intro h; subst t
    have hz : neighborsWithin G Finset.univ a = ∅ := by
      ext y
      simp only [mem_neighborsWithin, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h.1 rfl
    simp [degree, hz] at hdt
  have htb : t ≠ b := by
    intro h; subst t
    have hz : neighborsWithin G Finset.univ b = ∅ := by
      ext y
      simp only [mem_neighborsWithin, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h.2.1 rfl
    simp [degree, hz] at hdt
  refine ⟨t, hts, hta, htb, (alt_endpoint hab hta htb).mp hdt.2, ht, ?_⟩
  intro x y hxa hxb
  refine (switch_leave_outside (B.alternating_closed a b s) hxa hxb y).trans ?_
  change (@ite Prop (G.Reachable s x) (Classical.propDecidable _)
    (B.leave.Adj x (switchPerm a b y)) (B.leave.Adj x y)) ↔ _
  by_cases hx : x = s ∨ x = t
  · simp [hx, ((ht x).mpr hx).1]
  rw [ite_eq_right hx]
  by_cases hr : G.Reachable s x
  · rw [ite_eq_left hr]
    have hne : degree G x ≠ 1 := fun he => hx ((ht x).mp ⟨hr, he⟩)
    have hh : B.leave.Adj x a ↔ B.leave.Adj x b := by
      have hh' : ¬ (B.leave.Adj x a ↔ ¬ B.leave.Adj x b) :=
        fun he => hne ((alt_endpoint (B := B) hab hxa hxb).mpr he)
      tauto
    by_cases hya : y = a
    · subst y; simpa only [switchPerm_left] using hh.symm
    by_cases hyb : y = b
    · subst y; simpa only [switchPerm_right] using hh
    rw [switchPerm_fixed hya hyb]
  · rw [ite_eq_right hr]

private theorem walk_start_closed [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (hst : s ≠ t) (hs : degree G s = 1) :
    ∀ y, G.Adj s y → y ∈ p.support := by
  intro y hy
  cases p with
  | nil => exact (hst rfl).elim
  | @cons _ v _ h q =>
    have hv : v ∈ neighborsWithin G Finset.univ _ := mem_neighborsWithin.mpr ⟨Finset.mem_univ _, h⟩
    have hy' : y ∈ neighborsWithin G Finset.univ _ := mem_neighborsWithin.mpr ⟨Finset.mem_univ _, hy⟩
    have hle : (neighborsWithin G Finset.univ _).card ≤ 1 := Nat.le_of_eq hs
    have he := (Finset.card_le_one.mp hle) y hy' v hv
    subst y
    simp

/-- A nontrivial switch from a missing color has a maximal simple alternating
path witness: no edge of the two-color graph can extend it at either end. -/
theorem switchFrom_maximal_path [Fintype V] (hab : a ≠ b) {s : V} (hsa : B.leave.Adj s a)
    (hsb : s ≠ b) (hs : ¬ B.leave.Adj s b) :
    ∃ t, t ≠ s ∧ ∃ p : (B.alternatingGraph a b).Walk s t, p.IsPath ∧
      (∀ y, (B.alternatingGraph a b).Adj s y → y ∈ p.support) ∧
      (∀ y, (B.alternatingGraph a b).Adj t y → y ∈ p.support) := by
  let G := B.alternatingGraph a b
  have hd : degree G s = 1 := (alt_endpoint hab hsa.1 hsb).mpr ⟨fun _ => hs, fun _ => hsa⟩
  obtain ⟨t, hts, ht⟩ := component_endpoints G (alt_degree_le hab) hd
  have hdt := (ht t).mpr (Or.inr rfl)
  obtain ⟨p, hp⟩ := hdt.1.exists_isPath
  refine ⟨t, hts, p, hp, walk_start_closed p hts.symm hd, ?_⟩
  intro y hy
  simpa using walk_start_closed p.reverse hts hdt.2 y hy

theorem switchFrom_singleton {s : V} (ha : B.leave.Adj s a) (hb : B.leave.Adj s b) :
    (B.switchFrom a b s).blocks = B.blocks := by
  classical
  let G := B.alternatingGraph a b
  let S : Set V := {x | G.Reachable s x}
  have hr (x : V) (hx : x ∈ S) : x = s := by
    obtain ⟨p⟩ := (show G.Reachable s x from hx)
    cases p with
    | nil => rfl
    | cons h _ =>
      exact False.elim (h.2.2.2.2.elim (fun h => ha.2 (color_covers h)) (fun h => hb.2 (color_covers h)))
  have hf (t : Finset V) (ht : t ∈ B.blocks) : switchBlock a b S t = t := by
    by_cases hm : Moves a b S t
    · have hn : a ∉ t ∧ b ∉ t := by
        obtain ⟨x, hx, _, _, hxs⟩ := hm
        have hs : s ∈ t := (hr x hxs) ▸ hx
        exact ⟨fun hat => ha.2 ⟨t, ht, hs, hat⟩, fun hbt => hb.2 ⟨t, ht, hs, hbt⟩⟩
      exact switchBlock_eq_of_inside hn.1 hn.2 Finset.Subset.rfl
    · exact ite_eq_right hm
  change B.blocks.image (switchBlock a b S) = B.blocks
  ext t
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, he⟩
    rw [hf q hq] at he
    exact he ▸ hq
  · intro ht
    exact ⟨t, ht, hf t ht⟩

/-- The §3 triangle observation, in the form needed for later repackings. -/
theorem switchFrom_triangle_or_endpoint [Fintype V] {s t : V} (hab : a ≠ b)
    (hsa : B.leave.Adj s a) (hst : B.leave.Adj s t) (htb : B.leave.Adj t b) (hta : t ≠ a)
    (hsb : s ≠ b) :
    ((B.switchFrom a b s).leave.Adj s t ∧ (B.switchFrom a b s).leave.Adj s b ∧
      (B.switchFrom a b s).leave.Adj t b) ∨
    ((B.alternatingGraph a b).Reachable s t ∧ degree (B.alternatingGraph a b) t = 1) := by
  classical
  by_cases hl : B.leave.Adj s b
  · left
    have he := switchFrom_singleton hsa hl
    have same (x y : V) : (B.switchFrom a b s).leave.Adj x y ↔ B.leave.Adj x y := by
      simp only [leave_adj, Covered, he]
    exact ⟨(same _ _).mpr hst, (same _ _).mpr hl, (same _ _).mpr htb⟩
  · let G := B.alternatingGraph a b
    have hd : degree G s = 1 := (alt_endpoint hab hsa.1 hsb).mpr ⟨fun _ => hl, fun _ => hsa⟩
    obtain ⟨r, hrs, hr⟩ := component_endpoints G (alt_degree_le hab) hd
    by_cases ht : t = r
    · right
      exact (hr t).mpr (Or.inr ht)
    · left
      have hs' := switch_leave_outside (B.alternating_closed a b s) hsa.1 hsb b
      change (B.switchFrom a b s).leave.Adj s b ↔
        (@ite Prop (G.Reachable s s) (Classical.propDecidable _)
          (B.leave.Adj s (switchPerm a b b)) (B.leave.Adj s b)) at hs'
      rw [ite_eq_left (SimpleGraph.Reachable.refl s), switchPerm_right] at hs'
      have ht' := switch_leave_outside (B.alternating_closed a b s) hta htb.1 b
      change (B.switchFrom a b s).leave.Adj t b ↔
        (@ite Prop (G.Reachable s t) (Classical.propDecidable _)
          (B.leave.Adj t (switchPerm a b b)) (B.leave.Adj t b)) at ht'
      have htB : (B.switchFrom a b s).leave.Adj t b := by
        apply ht'.mpr
        by_cases htR : G.Reachable s t
        · rw [ite_eq_left htR, switchPerm_right]
          by_contra htA
          have hdeg := (alt_endpoint hab hta htb.1).mpr (by tauto)
          exact ((hr t).mp ⟨htR, hdeg⟩).elim hst.1.symm ht
        · rwa [ite_eq_right htR]
      exact ⟨(switchFrom_leave_outside hsa.1 hsb hta htb.1).mpr hst, hs'.mpr hsa, htB⟩

/-- The statement of Lemma 3.3. -/
def BalancedRepacking [Fintype V] (U : Finset V) (B : PSTS V) : Prop :=
  ∃ C, Repacking U B C ∧ ∀ ⦃x y⦄, x ∉ U → y ∉ U →
    degree C.leave x ≤ degree C.leave y + 2

private theorem same_side_endpoints [Fintype V] (B : PSTS V) {a b : V}
    (hab : a ≠ b) (hd : degree B.leave b < degree B.leave a) :
    ∃ s t, t ≠ s ∧ B.leave.Adj s a ∧ ¬B.leave.Adj s b ∧ B.leave.Adj t a ∧ ¬B.leave.Adj t b ∧
      (B.alternatingGraph a b).Reachable s t := by
  classical
  let NA := neighborsWithin B.leave Finset.univ a
  let NB := neighborsWithin B.leave Finset.univ b
  let A := NA.erase b
  let D := NB.erase a
  let P := A \ D
  let N := D \ A
  let G := B.alternatingGraph a b
  have ha (x : V) : x ∈ A ↔ x ≠ b ∧ B.leave.Adj x a := by
    simp only [A, NA, Finset.mem_erase, mem_neighborsWithin, Finset.mem_univ, true_and]
    exact and_congr_right (fun _ => ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩)
  have hb (x : V) : x ∈ D ↔ x ≠ a ∧ B.leave.Adj x b := by
    simp only [D, NB, Finset.mem_erase, mem_neighborsWithin, Finset.mem_univ, true_and]
    exact and_congr_right (fun _ => ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩)
  have hp (x : V) : x ∈ P ↔ x ≠ a ∧ x ≠ b ∧ B.leave.Adj x a ∧ ¬ B.leave.Adj x b := by
    simp only [P, Finset.mem_sdiff, ha, hb]
    have hh : B.leave.Adj x a → x ≠ a := fun h => h.1
    tauto
  have hn (x : V) : x ∈ N ↔ x ≠ a ∧ x ≠ b ∧ B.leave.Adj x b ∧ ¬ B.leave.Adj x a := by
    simp only [N, Finset.mem_sdiff, ha, hb]
    have hh : B.leave.Adj x b → x ≠ b := fun h => h.1
    tauto
  have hlt : N.card < P.card := by
    have hA := Finset.card_sdiff_add_card_inter A D
    have hD := Finset.card_sdiff_add_card_inter D A
    rw [Finset.inter_comm D A] at hD
    change P.card + (A ∩ D).card = A.card at hA
    change N.card + (A ∩ D).card = D.card at hD
    change NB.card < NA.card at hd
    have he : b ∈ NA ↔ a ∈ NB := by
      simp only [NA, NB, mem_neighborsWithin, Finset.mem_univ, true_and]
      exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
    by_cases h : b ∈ NA
    · have eA := Finset.card_erase_add_one h
      have eD := Finset.card_erase_add_one (he.mp h)
      change A.card + 1 = NA.card at eA
      change D.card + 1 = NB.card at eD
      omega
    · have eA : A = NA := Finset.erase_eq_of_notMem h
      have eD : D = NB := Finset.erase_eq_of_notMem (fun h' => h (he.mpr h'))
      rw [eA, eD] at hA hD
      omega
  have ends (x : V) (hx : x ∈ P) := by
    obtain ⟨hxa, hxb, hα, hβ⟩ := (hp x).mp hx
    exact component_endpoints G (alt_degree_le hab) ((alt_endpoint hab hxa hxb).mpr ⟨fun _ => hβ, fun _ => hα⟩)
  let f (x : V) : V := if hx : x ∈ P then Classical.choose (ends x hx) else x
  have hf (x : V) (hx : x ∈ P) : f x ≠ x ∧ ∀ y,
      (G.Reachable x y ∧ degree G y = 1) ↔ y = x ∨ y = f x := by
    dsimp only [f]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (ends x hx)
  have hd' (x : V) (hx : x ∈ P) := ((hf x hx).2 (f x)).mpr (Or.inr rfl)
  by_contra hbad
  have hmaps (x : V) (hx : x ∈ P) : f x ∈ N := by
    have hfx : f x ∉ P := by
      intro hfP
      obtain ⟨_, _, hxa, hxb⟩ := (hp x).mp hx
      obtain ⟨_, _, hfa, hfb⟩ := (hp _).mp hfP
      exact hbad ⟨x, f x, (hf x hx).1, hxa, hxb, hfa, hfb, (hd' x hx).1⟩
    have hda : f x ≠ a := by
      intro he
      have hz : neighborsWithin G Finset.univ (f x) = ∅ := by
        ext y
        simp only [mem_neighborsWithin, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h => h.1 he
      have hd := (hd' x hx).2
      simp [degree, hz] at hd
    have hdb : f x ≠ b := by
      intro he
      have hz : neighborsWithin G Finset.univ (f x) = ∅ := by
        ext y
        simp only [mem_neighborsWithin, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h => h.2.1 he
      have hd := (hd' x hx).2
      simp [degree, hz] at hd
    have he := (alt_endpoint hab hda hdb).mp (hd' x hx).2
    rw [hp] at hfx
    exact (hn _).mpr (by tauto)
  apply (Nat.not_le_of_lt hlt)
  refine Finset.card_le_card_of_injOn f (fun x hx => hmaps x hx) ?_
  intro x hx y hy he
  have hr := (hd' x hx).1.trans (he ▸ (hd' y hy).1.symm)
  have hyD := ((hf y hy).2 y).mpr (Or.inl rfl)
  rcases ((hf x hx).2 y).mp ⟨hr, hyD.2⟩ with h | h
  · exact h.symm
  · have hyP := (hp y).mp hy
    have hyN := (hn (f x)).mp (hmaps x hx)
    rw [← h] at hyN
    exact (hyN.2.2.2 hyP.2.2.1).elim

private theorem balance_step [Fintype V] {U : Finset V} (B : PSTS V) {a b : V}
    (ha : a ∉ U) (hb : b ∉ U) (hd : degree B.leave b + 2 < degree B.leave a) :
    ∃ C, Repacking U B C ∧ degree C.leave a + 2 = degree B.leave a ∧
      degree C.leave b = degree B.leave b + 2 ∧
      ∀ x, x ≠ a → x ≠ b → degree C.leave x = degree B.leave x := by
  classical
  have hab : a ≠ b := by
    intro e; subst b; omega
  obtain ⟨s, t, hts, hsa, hsb, hta, htb, hst⟩ := same_side_endpoints B hab (by omega)
  have hsB : s ≠ b := by
    intro e; subst s
    -- t is reachable from s, so s has an incident alternating edge.
    obtain ⟨p⟩ := hst
    cases p with
    | nil => exact hts rfl
    | cons h _ => exact h.2.1 rfl
  have htB : t ≠ b := by
    intro e; subst t
    obtain ⟨p⟩ := hst.symm
    cases p with
    | nil => exact hts rfl
    | cons h _ => exact h.2.1 rfl
  obtain ⟨r, _, _, _, _, hends, hr⟩ := switchFrom_endpoint_rule hab hsa.1 hsB hsa hsb
  have he := (hends t).mp ⟨hst, (alt_endpoint hab hta.1 htB).mpr ⟨fun _ => htb, fun _ => hta⟩⟩
  rcases he with he | he
  · exact (hts he).elim
  subst r
  let C := B.switchFrom a b s
  have hcol : C.leave.Adj a b ↔ B.leave.Adj a b := switchFrom_leave_colors s
  have hcol' : C.leave.Adj b a ↔ B.leave.Adj b a := by
    exact ⟨fun h => (hcol.mp h.symm).symm, fun h => (hcol.mpr h.symm).symm⟩
  have hA : neighborsWithin C.leave Finset.univ a = ((neighborsWithin B.leave Finset.univ a).erase s).erase t := by
    ext x
    simp only [mem_neighborsWithin, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hxa : x = a
    · subst x
      simp
    by_cases hxb : x = b
    · subst x
      rw [hcol]
      exact ⟨fun h => ⟨htB.symm, hsB.symm, h⟩, fun h => h.2.2⟩
    rw [C.leave.adj_comm, B.leave.adj_comm, hr x a hxa hxb, switchPerm_left]
    by_cases hxs : x = s
    · subst x; simp only [true_or, ite_true, hsb, ne_self_iff_false, false_and, and_false]
    by_cases hxt : x = t
    · subst x; simp only [or_true, ite_true, htb, ne_self_iff_false, false_and]
    · simp [hxs, hxt]
  have hB : neighborsWithin C.leave Finset.univ b = insert t (insert s (neighborsWithin B.leave Finset.univ b)) := by
    ext x
    simp only [mem_neighborsWithin, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hxb : x = b
    · subst x
      simp [hsB.symm, htB.symm]
    by_cases hxa : x = a
    · subst x
      rw [hcol']
      simp only [hta.1.symm, hsa.1.symm, false_or]
    rw [C.leave.adj_comm, B.leave.adj_comm, hr x b hxa hxb, switchPerm_right]
    by_cases hxs : x = s
    · subst x; simp only [true_or, ite_true, hsa, true_or, or_true]
    by_cases hxt : x = t
    · subst x; simp only [or_true, ite_true, hta, true_or]
    · simp [hxs, hxt]
  refine ⟨C, switchFrom_repacking ha hb s, ?_, ?_, ?_⟩
  · have h₁ := Finset.card_erase_add_one (s := neighborsWithin B.leave Finset.univ a)
      (a := s) (mem_neighborsWithin.mpr ⟨Finset.mem_univ _, hsa.symm⟩)
    have h₂ := Finset.card_erase_add_one (s := (neighborsWithin B.leave Finset.univ a).erase s)
      (a := t) (Finset.mem_erase.mpr ⟨hts, mem_neighborsWithin.mpr ⟨Finset.mem_univ _, hta.symm⟩⟩)
    unfold degree
    rw [hA]
    omega
  · have h₁ : s ∉ neighborsWithin B.leave Finset.univ b := fun h => hsb (mem_neighborsWithin.mp h).2.symm
    have h₂ : t ∉ insert s (neighborsWithin B.leave Finset.univ b) := by
      rw [Finset.mem_insert]
      exact fun h => h.elim hts (fun h => htb (mem_neighborsWithin.mp h).2.symm)
    unfold degree
    rw [hB, Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁]
  · intro x hxa hxb
    exact switch_degree_outside (B.alternating_closed a b s) hxa hxb

/-- Lemma 3.3: balance leave degrees on the new side by minimizing the sum of squares. -/
theorem exists_balanced_repacking [Fintype V] (U : Finset V) (B : PSTS V) : BalancedRepacking U B := by
  classical
  let W : Finset V := Uᶜ
  let score (D : PSTS V) := ∑ x ∈ W, (degree D.leave x)^2
  have hex : ∃ n, ∃ D, Repacking U B D ∧ score D = n := ⟨score B, B, Repacking.refl _ _, rfl⟩
  obtain ⟨C, hc, hmin⟩ := Nat.find_spec hex
  refine ⟨C, hc, ?_⟩
  intro a b ha hb
  by_contra! hd
  obtain ⟨D, hD, hda, hdb, hrest⟩ := balance_step C ha hb hd
  have hab : a ≠ b := by
    intro e; subst b; omega
  have hmA : a ∈ W := Finset.mem_compl.mpr ha
  have hmB : b ∈ W.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_compl.mpr hb⟩
  have sum_split (E : PSTS V) : score E =
      (∑ x ∈ (W.erase a).erase b, (degree E.leave x)^2) + (degree E.leave b)^2 + (degree E.leave a)^2 := by
    unfold score
    rw [← Finset.sum_erase_add W (fun x => (degree E.leave x)^2) hmA,
      ← Finset.sum_erase_add (W.erase a) (fun x => (degree E.leave x)^2) hmB]
  have heq : (∑ x ∈ (W.erase a).erase b, (degree D.leave x)^2) =
      ∑ x ∈ (W.erase a).erase b, (degree C.leave x)^2 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_erase] at hx
    rw [hrest _ hx.2.1 hx.1]
  have hlo : (degree D.leave b)^2 + (degree D.leave a)^2 < (degree C.leave b)^2 + (degree C.leave a)^2 := by
    have he : (degree C.leave a)^2 = (degree D.leave a)^2 + 4 * degree D.leave a + 4 := by
      rw [← hda]; ring
    rw [hdb, he]
    have he' : (degree C.leave b + 2)^2 = (degree C.leave b)^2 + 4 * degree C.leave b + 4 := by ring
    rw [he']
    omega
  have hlt : score D < score C := by rw [sum_split D, sum_split C, heq]; omega
  have hleast := Nat.find_min' hex ⟨D, hc.trans hD, rfl⟩
  omega

end PSTS
end BryantHorsley

#print axioms BryantHorsley.Repacking.card_through
#print axioms BryantHorsley.PSTS.switch_repacking
#print axioms BryantHorsley.PSTS.switch_leave_outside

#print axioms BryantHorsley.PSTS.leave_edge_add
#print axioms BryantHorsley.Repacking.edge_counts
#print axioms BryantHorsley.Repacking.card_block_type
#print axioms BryantHorsley.Repacking.card_incident_type
#print axioms BryantHorsley.PSTS.switchFrom_endpoint_rule
#print axioms BryantHorsley.PSTS.switchFrom_triangle_or_endpoint
#print axioms BryantHorsley.PSTS.exists_balanced_repacking

#print axioms BryantHorsley.PSTS.leave_degree_parity
#print axioms BryantHorsley.PSTS.maximal_iff_no_triangle
#print axioms BryantHorsley.PSTS.underlyingColoring
#print axioms BryantHorsley.PSTS.switchFrom_maximal_path
