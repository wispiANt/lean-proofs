module

public import Mathlib

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

universe u v

/-- A packing of triples: a distinct pair determines at most one block. -/
structure PSTS (V : Type u) where
  blocks : Finset (Finset V)
  triple : ∀ ⦃t⦄, t ∈ blocks → t.card = 3
  pair_unique : ∀ ⦃s t x y⦄, s ∈ blocks → t ∈ blocks → x ≠ y →
    x ∈ s → y ∈ s → x ∈ t → y ∈ t → s = t

variable {V : Type u} {X : Type v}

namespace PSTS

/-- Pair coverage depends only on the block family, not its packing proof. -/
abbrev coveredBy (blocks : Finset (Finset V)) (x y : V) : Prop :=
  ∃ t ∈ blocks, x ∈ t ∧ y ∈ t

theorem coveredBy_comm (blocks : Finset (Finset V)) (x y : V) :
    coveredBy blocks x y ↔ coveredBy blocks y x :=
  ⟨fun ⟨t, ht, hx, hy⟩ => ⟨t, ht, hy, hx⟩, fun ⟨t, ht, hy, hx⟩ => ⟨t, ht, hx, hy⟩⟩

def Covered (B : PSTS V) (x y : V) : Prop := coveredBy B.blocks x y

theorem covered_comm (B : PSTS V) (x y : V) : B.Covered x y ↔ B.Covered y x :=
  coveredBy_comm B.blocks x y

/-- The unused-pair graph of a block family, without a packing hypothesis. -/
def leaveOf (blocks : Finset (Finset V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ coveredBy blocks x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 ((coveredBy_comm blocks _ _).mpr h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def leave (B : PSTS V) : SimpleGraph V := leaveOf B.blocks

@[simp] theorem leave_adj (B : PSTS V) (x y : V) :
    B.leave.Adj x y ↔ x ≠ y ∧ ¬ B.Covered x y := Iff.rfl

def used (B : PSTS V) : SimpleGraph V := B.leaveᶜ

theorem used_adj (B : PSTS V) (x y : V) :
    B.used.Adj x y ↔ x ≠ y ∧ B.Covered x y := by
  classical
  change (x ≠ y ∧ ¬ (x ≠ y ∧ ¬ B.Covered x y)) ↔ _
  by_cases h : x = y <;> simp [h]

def Complete (B : PSTS V) : Prop := ∀ ⦃x y⦄, x ≠ y → B.Covered x y

def Maximal (B : PSTS V) : Prop := ∀ C : PSTS V, B.blocks ⊆ C.blocks → C.blocks = B.blocks

structure Embedding (A : PSTS V) (B : PSTS X) where
  points : V ↪ X
  block_mem : ∀ ⦃t⦄, t ∈ A.blocks → t.map points ∈ B.blocks

def EmbedsAt (A : PSTS V) (w : ℕ) [Fintype V] : Prop :=
  ∃ B : PSTS (Fin (Fintype.card V + w)), Nonempty (A.Embedding B)

def EmbedsCompletelyAt (A : PSTS V) (w : ℕ) [Fintype V] : Prop :=
  ∃ B : PSTS (Fin (Fintype.card V + w)), B.Complete ∧ Nonempty (A.Embedding B)

/-- The number of old vertices of a block. Use 3, 2, 1, 0 for U3, U2W, UW2, W3. -/
noncomputable def blockType (U t : Finset V) : ℕ := by
  classical exact (t ∩ U).card

noncomputable def blocksOfType (B : PSTS V) (U : Finset V) (i : ℕ) : Finset (Finset V) := by
  classical exact B.blocks.filter (fun t => blockType U t = i)

noncomputable def through (B : PSTS V) (x : V) : Finset (Finset V) := by
  classical exact B.blocks.filter (fun t => x ∈ t)

@[simp] theorem mem_through {B : PSTS V} {x : V} {t : Finset V} :
    t ∈ B.through x ↔ t ∈ B.blocks ∧ x ∈ t := by classical simp [through]

@[simp] theorem mem_blocksOfType {B : PSTS V} {U t : Finset V} {i : ℕ} :
    t ∈ B.blocksOfType U i ↔ t ∈ B.blocks ∧ blockType U t = i := by
  classical simp [blocksOfType]

theorem type_le {B : PSTS V} {U t : Finset V} (ht : t ∈ B.blocks) : blockType U t ≤ 3 := by
  classical
  simpa [blockType, B.triple ht] using Finset.card_le_card (Finset.inter_subset_left : t ∩ U ⊆ t)

theorem type_three {B : PSTS V} {U t : Finset V} (ht : t ∈ B.blocks) :
    blockType U t = 3 ↔ t ⊆ U := by
  classical
  change (t ∩ U).card = 3 ↔ _
  constructor
  · intro h
    exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, B.triple ht]))
  · intro h
    rw [Finset.inter_eq_left.mpr h, B.triple ht]

/-- An edge of the underlying graph has color z precisely when xyz is a block. -/
noncomputable def HasColor (B : PSTS V) (x y z : V) : Prop := by
  classical exact x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x,y,z} : Finset V) ∈ B.blocks

theorem eq_triple {B : PSTS V} {t : Finset V} (ht : t ∈ B.blocks)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) :
    t = (by classical exact ({x,y,z} : Finset V)) := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · simp [B.triple ht, hxy, hxz, hyz]

theorem exists_third {B : PSTS V} {t : Finset V} (ht : t ∈ B.blocks)
    {x y : V} (hxy : x ≠ y) :
    ∃ z ∈ t, z ≠ x ∧ z ≠ y := by
  classical
  by_contra! h
  have hs : t ⊆ {x,y} := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr (h z hz)
  have hc := Finset.card_le_card hs
  simp [B.triple ht, hxy] at hc

theorem used_iff_color (B : PSTS V) (x y : V) :
    B.used.Adj x y ↔ ∃ z, B.HasColor x y z := by
  classical
  rw [used_adj]
  change _ ↔ ∃ z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x,y,z} : Finset V) ∈ B.blocks
  constructor
  · rintro ⟨hne, t, ht, hx, hy⟩
    obtain ⟨z, hz, hzx, hzy⟩ := B.exists_third ht hne
    exact ⟨z, hne, hzx.symm, hzy.symm, B.eq_triple ht hne hzx.symm hzy.symm hx hy hz ▸ ht⟩
  · rintro ⟨z, hne, _, _, ht⟩
    exact ⟨hne, _, ht, by simp, by simp⟩

theorem color_unique {B : PSTS V} {x y a b : V}
    (ha : B.HasColor x y a) (hb : B.HasColor x y b) : a = b := by
  classical
  change x ≠ y ∧ x ≠ a ∧ y ≠ a ∧ ({x,y,a} : Finset V) ∈ B.blocks at ha
  change x ≠ y ∧ x ≠ b ∧ y ≠ b ∧ ({x,y,b} : Finset V) ∈ B.blocks at hb
  have e := B.pair_unique ha.2.2.2 hb.2.2.2 ha.1 (by simp) (by simp : y ∈ ({x,y,a} : Finset V))
    (by simp) (by simp : y ∈ ({x,y,b} : Finset V))
  have h : a ∈ ({x,y,b} : Finset V) := e ▸ (by simp)
  simpa [ha.2.1.symm, ha.2.2.1.symm] using h

theorem color_proper {B : PSTS V} {x y z a : V}
    (hy : B.HasColor x y a) (hz : B.HasColor x z a) : y = z := by
  classical
  change x ≠ y ∧ x ≠ a ∧ y ≠ a ∧ ({x,y,a} : Finset V) ∈ B.blocks at hy
  change x ≠ z ∧ x ≠ a ∧ z ≠ a ∧ ({x,z,a} : Finset V) ∈ B.blocks at hz
  have e := B.pair_unique hy.2.2.2 hz.2.2.2 hy.2.1 (by simp) (by simp : a ∈ ({x,y,a} : Finset V))
    (by simp) (by simp : a ∈ ({x,z,a} : Finset V))
  have h : y ∈ ({x,z,a} : Finset V) := e ▸ (by simp)
  simpa [hy.1.symm, hy.2.2.1] using h

end PSTS

namespace Graph

noncomputable def neighborsWithin (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V := by
  classical exact S.filter (G.Adj x)

@[simp] theorem mem_neighborsWithin {G : SimpleGraph V} {S : Finset V} {x y : V} :
    y ∈ neighborsWithin G S x ↔ y ∈ S ∧ G.Adj x y := by classical simp [neighborsWithin]

noncomputable def degree [Fintype V] (G : SimpleGraph V) (x : V) : ℕ :=
  (neighborsWithin G Finset.univ x).card

noncomputable def maxDegree [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (degree G)

noncomputable def edgeCount [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.edgeFinset.card

theorem edgeCount_eq_natCard [Fintype V] (G : SimpleGraph V) : edgeCount G = Nat.card G.edgeSet := by
  classical rw [edgeCount, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-- Induced graph with vertex type the chosen set. -/
def induced (G : SimpleGraph V) (U : Finset V) : SimpleGraph {x // x ∈ U} :=
  G.comap (fun x => x.val)

def cross (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ U) ↔ (y ∉ U))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem sum_degree [Fintype V] (G : SimpleGraph V) :
    ∑ x, degree G x = 2 * edgeCount G := by
  classical
  have h (x : V) : neighborsWithin G Finset.univ x = G.neighborFinset x := by
    ext y
    simp
  simpa only [degree, h, SimpleGraph.degree, edgeCount] using G.sum_degrees_eq_twice_card_edges

end Graph

namespace PSTS

open BryantHorsley.Graph

theorem used_neighbors (B : PSTS V) (S : Finset V) (x : V) :
    neighborsWithin B.used S x = (by classical exact (B.through x).biUnion (fun t => t.erase x ∩ S)) := by
  classical
  ext y
  simp only [mem_neighborsWithin, used_adj, Covered, Finset.mem_biUnion, mem_through,
    Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨hy, hne, t, ht, hx, hyt⟩
    exact ⟨t, ⟨ht, hx⟩, ⟨hne.symm, hyt⟩, hy⟩
  · rintro ⟨t, ⟨ht, hx⟩, ⟨hne, hyt⟩, hy⟩
    exact ⟨hy, hne.symm, t, ht, hx, hyt⟩

theorem card_used_neighbors (B : PSTS V) (S : Finset V) (x : V) :
    (neighborsWithin B.used S x).card =
      ∑ t ∈ B.through x, (by classical exact (t.erase x ∩ S).card) := by
  classical
  rw [B.used_neighbors, Finset.card_biUnion]
  intro s hs t ht hst
  change Disjoint (s.erase x ∩ S) (t.erase x ∩ S)
  rw [Finset.disjoint_left]
  intro y hys hyt
  simp only [Finset.mem_coe, mem_through] at hs ht
  simp only [Finset.mem_inter, Finset.mem_erase] at hys hyt
  exact hst (B.pair_unique hs.1 ht.1 hys.1.1.symm hs.2 hys.1.2 ht.2 hyt.1.2)

theorem degree_partition (B : PSTS V) (S : Finset V) (x : V) :
    (neighborsWithin B.leave S x).card + (neighborsWithin B.used S x).card =
      (by classical exact (S.erase x).card) := by
  classical
  have hu : (S.erase x).filter (B.Covered x) = neighborsWithin B.used S x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, mem_neighborsWithin, used_adj]
    tauto
  have hl : (S.erase x).filter (fun y => ¬ B.Covered x y) = neighborsWithin B.leave S x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, mem_neighborsWithin, leave_adj]
    tauto
  rw [← hu, ← hl, add_comm, Finset.card_filter_add_card_filter_not]

theorem leave_degree_add [Fintype V] (B : PSTS V) (x : V) :
    degree B.leave x + 2 * (B.through x).card = Fintype.card V - 1 := by
  classical
  have h := B.degree_partition Finset.univ x
  rw [B.card_used_neighbors] at h
  simp only [Finset.inter_univ, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h
  have hs : (∑ t ∈ B.through x, (t.erase x).card) = ∑ _t ∈ B.through x, 2 := by
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨hb, hx⟩ := mem_through.mp ht
    have he := Finset.card_erase_add_one hx
    rw [B.triple hb] at he
    omega
  rw [hs] at h
  simpa [degree, mul_comm] using h

theorem leave_degree_parity [Fintype V] (B : PSTS V) (x : V) :
    degree B.leave x % 2 = (Fintype.card V - 1) % 2 := by
  have h := B.leave_degree_add x
  omega

/-- Insert a triple all of whose pairs are unused. -/
noncomputable def insertBlock (B : PSTS V) (t : Finset V) (hc : t.card = 3)
    (hfree : ∀ ⦃x y⦄, x ∈ t → y ∈ t → x ≠ y → B.leave.Adj x y) : PSTS V := by
  classical
  refine ⟨insert t B.blocks, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hc
    · exact B.triple hs
  · intro s r x y hs hr hxy hxs hys hxr hyr
    change s ∈ insert t B.blocks at hs
    change r ∈ insert t B.blocks at hr
    rcases Finset.mem_insert.mp hs with hst | hs <;> rcases Finset.mem_insert.mp hr with hrt | hr
    · exact hst.trans hrt.symm
    · exact False.elim ((hfree (hst ▸ hxs) (hst ▸ hys) hxy).2 ⟨r, hr, hxr, hyr⟩)
    · exact False.elim ((hfree (hrt ▸ hxr) (hrt ▸ hyr) hxy).2 ⟨s, hs, hxs, hys⟩)
    · exact B.pair_unique hs hr hxy hxs hys hxr hyr

end PSTS

namespace Graph

/-- At a vertex on the chosen side, the internal and cross neighbors partition its neighbors. -/
theorem within_add_cross [Fintype V] (G : SimpleGraph V) {U : Finset V} {x : V} (hx : x ∈ U) :
    (neighborsWithin G U x).card + degree (cross G U) x = degree G x := by
  classical
  let N := neighborsWithin G Finset.univ x
  have h₁ : N.filter (fun y => y ∈ U) = neighborsWithin G U x := by
    ext y
    simp [N, and_comm]
  have h₂ : N.filter (fun y => y ∉ U) = neighborsWithin (cross G U) Finset.univ x := by
    ext y
    simp only [N, mem_neighborsWithin, Finset.mem_filter, Finset.mem_univ, true_and]
    change (G.Adj x y ∧ y ∉ U) ↔ (G.Adj x y ∧ (x ∈ U ↔ y ∉ U))
    simp [hx]
  rw [degree, degree, ← h₁, ← h₂, Finset.card_filter_add_card_filter_not]

theorem cross_count [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    edgeCount (cross G U) = ∑ x ∈ U, degree (cross G U) x := by
  classical
  let H := cross G U
  let W : Finset V := Uᶜ
  have h : H.IsBipartiteWith (↑U : Set V) (↑W : Set V) := by
    constructor
    · simpa [W] using disjoint_compl_right (a := (↑U : Set V))
    · intro x y hxy
      have he : x ∈ U ↔ y ∉ U := hxy.2
      simp only [W, Finset.mem_coe, Finset.mem_compl]
      tauto
  have hd (x : V) : degree H x = H.degree x := by
    simp [degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, neighborsWithin]
  change H.edgeFinset.card = ∑ x ∈ U, degree H x
  simp_rw [hd]
  exact (H.isBipartiteWith_sum_degrees_eq_card_edges h).symm

theorem cross_compl [Fintype V] (G : SimpleGraph V) (U : Finset V) [DecidableEq V] :
    cross G Uᶜ = cross G U := by
  ext x y
  change (_ ∧ (x ∈ Uᶜ ↔ y ∉ Uᶜ)) ↔ (_ ∧ (x ∈ U ↔ y ∉ U))
  simp only [Finset.mem_compl, not_not]
  tauto

theorem induced_count [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    2 * edgeCount (induced G U) = ∑ x ∈ U, (neighborsWithin G U x).card := by
  classical
  rw [← sum_degree]
  have he (x : {x // x ∈ U}) : degree (induced G U) x = (neighborsWithin G U x.val).card := by
    unfold degree
    rw [← Finset.card_map (f := Function.Embedding.subtype (fun x => x ∈ U))]
    congr 1
    ext y
    simp only [Finset.mem_map, mem_neighborsWithin, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hz⟩
      exact ⟨⟨y, hy⟩, hz, rfl⟩
  simp_rw [he]
  exact (Finset.sum_subtype (p := fun x => x ∈ U) U (fun _ => Iff.rfl)
    (fun x => (neighborsWithin G U x).card)).symm

theorem edge_split [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    edgeCount G = edgeCount (induced G U) + edgeCount (cross G U) + edgeCount (induced G Uᶜ) := by
  classical
  have aux (S : Finset V) : (∑ x ∈ S, degree G x) =
      2 * edgeCount (induced G S) + edgeCount (cross G S) := by
    rw [induced_count, cross_count, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ hx => (within_add_cross G hx).symm)
  have h := Finset.sum_add_sum_compl U (degree G)
  rw [aux U, aux Uᶜ, cross_compl, sum_degree] at h
  omega

end Graph

namespace PSTS
open BryantHorsley.Graph

/-- Incidences between points on S and an arbitrary family of blocks. -/
theorem sum_incidence (S : Finset V) (T : Finset (Finset V)) :
    (by classical exact ∑ x ∈ S, (T.filter (fun t => x ∈ t)).card) = ∑ t ∈ T, blockType S t := by
  classical
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := T) (fun (x : V) (t : Finset V) => x ∈ t)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  have he (t : Finset V) : (S.filter (fun x => x ∈ t)).card = blockType S t := by
    unfold blockType
    congr 1
    ext x
    simp [and_comm]
  simpa only [he] using h

theorem sum_through [Fintype V] (B : PSTS V) : ∑ x, (B.through x).card = 3 * B.blocks.card := by
  classical
  have h := sum_incidence (Finset.univ : Finset V) B.blocks
  rw [Finset.sum_const_nat (s := B.blocks) (f := blockType Finset.univ) (m := 3) (fun t ht => by simp [blockType, B.triple ht])] at h
  simpa [through, mul_comm] using h

set_option maxHeartbeats 1000000 in
theorem leave_edge_add [Fintype V] (B : PSTS V) :
    edgeCount B.leave + 3 * B.blocks.card = (Fintype.card V).choose 2 := by
  classical
  have h (x : V) : degree B.leave x + 2 * (B.through x).card = degree (⊤ : SimpleGraph V) x := by
    rw [B.leave_degree_add]
    have h' : neighborsWithin (⊤ : SimpleGraph V) Finset.univ x = Finset.univ.erase x := by
      ext y
      simp [ne_comm]
    simp [degree, h', Finset.card_erase_of_mem (Finset.mem_univ x)]
  have hs : (∑ x, (degree B.leave x + 2 * (B.through x).card)) = ∑ x, degree (⊤ : SimpleGraph V) x :=
    Finset.sum_congr rfl (fun x _ => h x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_degree, B.sum_through] at hs
  have ht : edgeCount (⊤ : SimpleGraph V) = (Fintype.card V).choose 2 := by
    have hh := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hh
    exact (edgeCount_eq_natCard _).trans hh
  rw [ht] at hs
  omega

theorem maximal_iff_no_triangle (B : PSTS V) : B.Maximal ↔
    ¬ ∃ x y z, B.leave.Adj x y ∧ B.leave.Adj y z ∧ B.leave.Adj z x := by
  classical
  constructor
  · intro hm
    rintro ⟨x, y, z, hxy, hyz, hzx⟩
    let t : Finset V := {x,y,z}
    have hc : t.card = 3 := by simp [t, hxy.1, hyz.1, hzx.1.symm]
    have hfree : ∀ ⦃p q⦄, p ∈ t → q ∈ t → p ≠ q → B.leave.Adj p q := by
      intro p q hp hq hpq
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact (hpq rfl).elim | assumption | exact hxy.symm | exact hyz.symm | exact hzx.symm
    let C := B.insertBlock t hc hfree
    have hsub : B.blocks ⊆ C.blocks := Finset.subset_insert _ _
    have ht : t ∈ C.blocks := Finset.mem_insert_self _ _
    exact hxy.2 ⟨t, hm C hsub ▸ ht, by simp [t], by simp [t]⟩
  · intro hm C hsub
    apply Finset.Subset.antisymm _ hsub
    intro t ht
    by_contra hnot
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by simp [C.triple ht] : 0 < t.card)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by simp [Finset.card_erase_of_mem hx, C.triple ht] : 0 < (t.erase x).card)
    obtain ⟨hyx, hyt⟩ := Finset.mem_erase.mp hy
    obtain ⟨z, hzt, hzx, hzy⟩ := C.exists_third ht hyx.symm
    have hl {p q : V} (hp : p ∈ t) (hq : q ∈ t) (hpq : p ≠ q) : B.leave.Adj p q := by
      refine ⟨hpq, ?_⟩
      rintro ⟨r, hr, hrp, hrq⟩
      exact hnot (C.pair_unique (hsub hr) ht hpq hrp hrq hp hq ▸ hr)
    exact hm ⟨x, y, z, hl hx hyt hyx.symm, hl hyt hzt hzy.symm, hl hzt hx hzx⟩

end PSTS

namespace Graph

/-- A proper coloring of the unordered edges, written on adjacent vertex pairs. -/
structure EdgeColoring (G : SimpleGraph V) (K : Type v) where
  color : ∀ ⦃x y⦄, G.Adj x y → K
  symmetric : ∀ ⦃x y⦄ (h : G.Adj x y), color h = color h.symm
  proper : ∀ ⦃x y z⦄ (hy : G.Adj x y) (hz : G.Adj x z), color hy = color hz → y = z

noncomputable def chromaticIndex (G : SimpleGraph V) : ℕ :=
  sInf {n | Nonempty (EdgeColoring G (Fin n))}

end Graph

namespace PSTS

noncomputable def underlyingColoring (B : PSTS V) : Graph.EdgeColoring B.used V := by
  classical
  let color {x y : V} (h : B.used.Adj x y) := Classical.choose ((B.used_iff_color x y).mp h)
  have hc {x y : V} (h : B.used.Adj x y) : B.HasColor x y (color h) :=
    Classical.choose_spec ((B.used_iff_color x y).mp h)
  refine ⟨@color, ?_, ?_⟩
  · intro x y h
    have h₂ := hc h.symm
    unfold HasColor at h₂
    apply B.color_unique (x := x) (y := y) (hc h)
    exact ⟨h₂.1.symm, h₂.2.2.1, h₂.2.1, by rw [Finset.insert_comm x y]; exact h₂.2.2.2⟩
  · intro x y z hy hz he
    exact B.color_proper (hc hy) (he.symm ▸ hc hz)

end PSTS
end BryantHorsley
