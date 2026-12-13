module

public import BryantHorsley.AHM
public import BryantHorsley.Fournier
public import BryantHorsley.L610
public import BryantHorsley.L41
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley
namespace Sec5

open Finset Colouring

section Augment

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem hit_of_profile {U t : Finset V} {B C : Finset (Finset V)}
    (h : profile U C = profile U B) (hB : ∀ s ∈ B, (s ∩ U).Nonempty)
    (ht : t ∈ C) : (t ∩ U).Nonempty := by
  have hm : t ∩ U ∈ profile U C := Multiset.mem_map.mpr ⟨t, ht, rfl⟩
  rw [h] at hm
  obtain ⟨s, hs, he⟩ := Multiset.mem_map.mp hm
  rw [← he]
  exact hB s hs

/-- Lemma 5.1, with the repacking represented by equality of block profiles. -/
theorem lemma_5_1 {U : Finset V} {B : Finset (Finset V)} (hB : IsPSTS B)
    {a x c : V} (ha : a ∉ U) (hx : x ∈ U) (hc : c ∉ U)
    (hax : Leave B a x) (hxc : Leave B x c) (hac : a ≠ c)
    (h2 : ∀ t ∈ B, (t ∩ U).Nonempty)
    (h3 : ∀ y ∈ U, ∃ w, w ∉ U ∧ Leave B y w)
    (h4 : (∃ w, w ∉ U ∧ Leave B c w) ∨
      ∃ d p q, d ∉ U ∧ p ∉ U ∧ q ∉ U ∧ p ≠ q ∧ Leave B p d ∧ Leave B q d) :
    Extends U B ({a, x, c} : Finset V) := by
  have via43 {C : Finset (Finset V)} (hC : IsPSTS C) (hprof : profile U C = profile U B)
      (hax' : Leave C a x) (hxc' : Leave C x c)
      (h3' : ∀ y ∈ U, ∃ w, w ∉ U ∧ Leave C y w) {w : V} (hw : w ∉ U)
      (hcw : Leave C c w) : Extends U B ({a, x, c} : Finset V) := by
    obtain ⟨D, hD, hnot, he⟩ := lemma_4_3 hC ha hx hax' hxc' hac (by
      intro t ht _
      obtain ⟨z, hz⟩ := hit_of_profile hprof h2 ht
      obtain ⟨hzt, hzU⟩ := mem_inter.mp hz
      exact ⟨z, hzt, fun e => hc (e ▸ hzU), hzU⟩) h3' hw hcw
    exact ⟨D, hD, hnot, he.trans hprof⟩
  by_cases h : ∃ w, w ∉ U ∧ Leave B c w
  · obtain ⟨w, hw, hcw⟩ := h
    exact via43 hB rfl hax hxc h3 hw hcw
  obtain ⟨d, p, q, hd, hp, hq, hpq, hpd, hqd⟩ := h4.resolve_left h
  have hdc : d ≠ c := fun e => h ⟨p, hp, e ▸ hpd.symm⟩
  have hpc : p ≠ c := fun e => h ⟨d, hd, e ▸ hpd⟩
  have hqc : q ≠ c := fun e => h ⟨d, hd, e ▸ hqd⟩
  obtain ⟨s, hs, hsd, hsc, havoid⟩ :
      ∃ s, s ∉ U ∧ Leave B s d ∧ s ≠ c ∧ x ∉ kComp B d c s := by
    by_cases hpx : x ∈ kComp B d c p
    · refine ⟨q, hq, hqd, hqc, fun hqx => ?_⟩
      have hpq' : q ∈ kComp B d c p := mem_kComp.mpr
        ((mem_kComp.mp hpx).trans (mem_kComp.mp hqx).symm)
      exact kComp_no_three hB hpq (fun e => hp (e ▸ hx)) (fun e => hq (e ▸ hx))
        hpq' hpx (.inl hpd.2) (.inl hqd.2) (.inr hxc.2)
    · exact ⟨p, hp, hpd, hpc, hpx⟩
  let S := kComp B d c s
  have havoidS : x ∉ S := havoid
  have hK : KClosed B S d c := kComp_closed hB hdc hsd.1 hsc
    (fun t ht hst hdt _ => hsd.2 ⟨t, ht, hst, hdt⟩)
  have hleave {y z : V} (hy : y ∈ U) (hz : Leave B y z) :
      Leave (switch B S d c) y (if y ∈ S then Equiv.swap d c z else z) := by
    by_cases hyS : y ∈ S
    · rw [if_pos hyS]
      have hfix : Equiv.swap d c y = y := Equiv.swap_apply_of_ne_of_ne
        (fun e => hd (e ▸ hy)) (fun e => hc (e ▸ hy))
      refine ⟨fun e => hz.1 ((Equiv.swap d c).injective (hfix.trans e)), ?_⟩
      change ¬ Used (switch B S d c) y (Equiv.swap d c z)
      rw [hK.used_switch_of_mem hyS, Equiv.swap_apply_self]
      exact hz.2
    · rw [if_neg hyS]
      by_cases hzS : z ∈ S
      · exact (hK.leave_switch_of_ne (by intro e; subst z; exact hK.a_nmem hzS)
          (by intro e; subst z; exact hK.b_nmem hzS) (fun e => hd (e ▸ hy))
          (fun e => hc (e ▸ hy)) hz.symm).symm
      · exact hK.leave_switch_of_not_mem hyS hzS hz
  refine via43 (hK.isPSTS_switch hB) (hK.profile_switch hd hc)
    ?_ ?_ ?_ hs ?_
  · exact (by simpa only [if_neg havoidS] using hleave hx hax.symm :
        Leave (switch B S d c) x a).symm
  · simpa only [if_neg havoidS] using hleave hx hxc
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := h3 y hy
    refine ⟨_, ?_, hleave hy hyz⟩
    split_ifs
    · exact fun hm => hz ((swap_mem_iff hd hc).mp hm)
    · exact hz
  · apply Leave.symm
    refine ⟨hsc, ?_⟩
    change ¬ Used (switch B S d c) s c
    rw [hK.used_switch_of_mem self_mem_kComp, Equiv.swap_apply_right]
    exact hsd.2

end Augment

section Counting

open BryantHorsley.Graph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem cross_incidence (U : Finset V) (B : PSTS V)
    (h : induced B.leave U = ⊥) :
    edgeCount (cross B.leave U) + 2 * ∑ t ∈ B.blocks, PSTS.blockType U t =
      U.card * (Fintype.card V - 1) := by
  have H (x : V) (hx : x ∈ U) : neighborsWithin B.leave U x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyU, hxy⟩ := mem_neighborsWithin.mp hy
    have hadj : (induced B.leave U).Adj ⟨x, hx⟩ ⟨y, hyU⟩ := hxy
    rw [h] at hadj
    exact hadj
  have H' (x : V) (hx : x ∈ U) :
      degree (cross B.leave U) x + 2 * (B.through x).card = Fintype.card V - 1 := by
    have he := within_add_cross B.leave hx
    rw [H x hx, card_empty, zero_add] at he
    rw [he, B.leave_degree_add]
  have hs := Finset.sum_congr (s₁ := U) rfl (fun x hx => H' x hx)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← cross_count, Finset.sum_const,
    nsmul_eq_mul] at hs
  have hi := PSTS.sum_incidence U B.blocks
  change (∑ x ∈ U, (B.through x).card) = _ at hi
  rwa [hi] at hs

private theorem profile_repacking {U : Finset V} {B C : PSTS V}
    (h : profile U C.blocks = profile U B.blocks) : Repacking U B C := by
  refine ⟨card_eq_of_profile h, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact and_congr_right (fun _ => not_congr (used_eq_of_profile h hx hy))
  · intro t ht
    exact mem_iff_of_profile ⟨B, rfl⟩ ⟨C, rfl⟩ h ht
  · intro x hx
    have h' := card_filter_mem_eq_of_profile h hx
    have hB := B.leave_degree_add x
    have hC := C.leave_degree_add x
    have he : (C.through x).card = (B.through x).card := by
      unfold PSTS.through
      convert h' using 2 <;> ext t <;> simp
    omega

private theorem repacking_compl_count {U : Finset V} {B C : PSTS V} (h : Repacking U B C) :
    edgeCount (induced C.leave Uᶜ) = edgeCount (induced B.leave Uᶜ) := by
  have h1 := B.leave_edge_add
  have h2 := C.leave_edge_add
  have h3 := edge_split B.leave U
  have h4 := edge_split C.leave U
  obtain ⟨_, hi, hx⟩ := h.edge_counts
  have hc := h.card_blocks
  omega

private theorem induced_of_used {U : Finset V} {B C : PSTS V}
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (C.Covered x y ↔ B.Covered x y)) :
    induced C.leave U = induced B.leave U := by
  ext x y
  change (x.val ≠ y.val ∧ ¬ C.Covered x y) ↔ (x.val ≠ y.val ∧ ¬ B.Covered x y)
  exact and_congr_right (fun hn => not_congr (h x x.property y y.property hn))

private theorem induced_insert_type_one {U : Finset V} {B C : PSTS V} {t : Finset V}
    (hC : C.blocks = insert t B.blocks) (ht1 : PSTS.blockType U t = 1) :
    induced C.leave U = induced B.leave U := by
  apply induced_of_used
  intro x hx y hy hxy
  simp only [PSTS.Covered, PSTS.coveredBy, hC]
  constructor
  · rintro ⟨s, hs, hxs, hys⟩
    rcases mem_insert.mp hs with rfl | hs
    · exfalso
      have hx' : x ∈ s ∩ U := mem_inter.mpr ⟨hxs, hx⟩
      have hy' : y ∈ s ∩ U := mem_inter.mpr ⟨hys, hy⟩
      exact hxy (Finset.card_le_one.mp (show (s ∩ U).card ≤ 1 from by
        unfold PSTS.blockType at ht1
        convert ht1.le using 2 <;> ext z <;> simp) x hx' y hy')
    · exact ⟨s, hs, hxs, hys⟩
  · rintro ⟨s, hs, hxs, hys⟩
    exact ⟨s, mem_insert_of_mem hs, hxs, hys⟩

private theorem insert_type_one {U : Finset V} {B C : PSTS V} {t : Finset V}
    (hC : C.blocks = insert t B.blocks) (ht : t ∉ B.blocks) (ht1 : PSTS.blockType U t = 1)
    (h : induced B.leave U = ⊥) :
    induced C.leave U = ⊥ ∧
      edgeCount (cross C.leave U) + 2 = edgeCount (cross B.leave U) ∧
      edgeCount (induced C.leave Uᶜ) + 1 = edgeCount (induced B.leave Uᶜ) := by
  have he : induced C.leave U = ⊥ := (induced_insert_type_one hC ht1).trans h
  refine ⟨he, ?_, ?_⟩
  · have h1 := cross_incidence U B h
    have h2 := cross_incidence U C he
    rw [hC, sum_insert ht, ht1] at h2
    omega
  · have h1 := B.leave_edge_add
    have h2 := C.leave_edge_add
    rw [hC, card_insert_of_notMem ht] at h2
    rw [edge_split _ U, h] at h1
    rw [edge_split _ U, he] at h2
    have h3 := cross_incidence U B h
    have h4 := cross_incidence U C he
    rw [hC, sum_insert ht, ht1] at h4
    omega

end Counting

section Trim

open BryantHorsley.Graph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem cross_degree_eq (B : PSTS V) (U : Finset V)
    (h : induced B.leave U = ⊥) {x : V} (hx : x ∈ U) :
    degree (cross B.leave U) x = degree B.leave x := by
  have hN : neighborsWithin B.leave U x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyU, hxy⟩ := mem_neighborsWithin.mp hy
    have hadj : (induced B.leave U).Adj ⟨x, hx⟩ ⟨y, hyU⟩ := hxy
    rw [h] at hadj
    exact hadj
  have he := within_add_cross B.leave hx
  simpa [hN] using he

private theorem sum_degrees_on (G : SimpleGraph V) (U : Finset V) :
    (∑ x ∈ U, degree G x) = 2 * edgeCount (induced G U) + edgeCount (cross G U) := by
  rw [induced_count, cross_count, ← sum_add_distrib]
  exact sum_congr rfl (fun _ hx => (within_add_cross G hx).symm)

private theorem two_neighbors {G : SimpleGraph V} {U : Finset V} {x : V}
    (h : 1 < (neighborsWithin G U x).card) :
    ∃ a c, a ∈ U ∧ c ∈ U ∧ a ≠ c ∧ G.Adj x a ∧ G.Adj x c := by
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp h
  exact ⟨a, c, (mem_neighborsWithin.mp ha).1, (mem_neighborsWithin.mp hc).1, hac,
    (mem_neighborsWithin.mp ha).2, (mem_neighborsWithin.mp hc).2⟩

private theorem trim_step (U : Finset V) (B : PSTS V)
    (hodd : (Fintype.card V - 1) % 2 = 1)
    (hU : induced B.leave U = ⊥)
    (h0 : ∀ t ∈ B.blocks, (t ∩ U).Nonempty)
    (hx : U.card < edgeCount (cross B.leave U))
    (hw : (Uᶜ : Finset V).card - 2 < 2 * edgeCount (induced B.leave Uᶜ)) :
    ∃ C : PSTS V, (∀ t ⊆ U, t ∈ B.blocks → t ∈ C.blocks) ∧
      induced C.leave U = ⊥ ∧ (∀ t ∈ C.blocks, (t ∩ U).Nonempty) ∧
      edgeCount (cross C.leave U) + 2 = edgeCount (cross B.leave U) ∧
      edgeCount (induced C.leave Uᶜ) + 1 = edgeCount (induced B.leave Uᶜ) ∧
      (C.blocksOfType U 1).card = (B.blocksOfType U 1).card + 1 := by
  classical
  let W := Uᶜ
  have hn (x : V) (hx : x ∈ U) :
      (neighborsWithin B.leave W x).card = degree (cross B.leave U) x := by
    unfold degree
    congr 1
    ext y
    simp [W, cross, hx, mem_neighborsWithin, and_left_comm, and_comm]
  have hpos (x : V) (hx : x ∈ U) : 0 < (neighborsWithin B.leave W x).card := by
    rw [hn x hx, cross_degree_eq B U hU hx]
    have := B.leave_degree_parity x
    omega
  have h3 : ∀ y ∈ U, ∃ w, w ∉ U ∧ Leave B.blocks y w := by
    intro y hy
    obtain ⟨w, hw⟩ := card_pos.mp (hpos y hy)
    exact ⟨w, mem_compl.mp (mem_neighborsWithin.mp hw).1, (mem_neighborsWithin.mp hw).2⟩
  obtain ⟨x, hxU, hx2⟩ : ∃ x ∈ U, 1 < (neighborsWithin B.leave W x).card := by
    by_contra hh
    push_neg at hh
    rw [cross_count] at hx
    have he := sum_le_sum (s := U) (g := fun _ => 1) (fun x hx => (hn x hx) ▸ hh x hx)
    simp at he
    omega
  obtain ⟨a, c, ha, hc, hac, hxa, hxc⟩ := two_neighbors hx2
  have h4 (a c : V) (ha : a ∈ W) (hc : c ∈ W) (hac : a ≠ c)
      (ha0 : ∀ w ∈ W, ¬ B.leave.Adj a w) (hc0 : ∀ w ∈ W, ¬ B.leave.Adj c w) :
      ∃ d p q, d ∉ U ∧ p ∉ U ∧ q ∉ U ∧ p ≠ q ∧ Leave B.blocks p d ∧ Leave B.blocks q d := by
    by_contra hno
    have hd (d : V) (hd : d ∈ W) : (neighborsWithin B.leave W d).card ≤ 1 := by
      by_contra! he
      obtain ⟨p, q, hp, hq, hpq, hdp, hdq⟩ := two_neighbors he
      exact hno ⟨d, p, q, mem_compl.mp hd, mem_compl.mp hp, mem_compl.mp hq, hpq, hdp.symm, hdq.symm⟩
    have hz (d : V) (h : ∀ w ∈ W, ¬ B.leave.Adj d w) : (neighborsWithin B.leave W d).card = 0 := by
      rw [card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr (fun w hw => (h w (mem_neighborsWithin.mp hw).1)
        (mem_neighborsWithin.mp hw).2)
    have hs := induced_count B.leave W
    rw [← add_sum_erase W _ ha, hz a ha0, zero_add] at hs
    have hc' : c ∈ W.erase a := mem_erase.mpr ⟨hac.symm, hc⟩
    rw [← add_sum_erase (W.erase a) _ hc', hz c hc0, zero_add] at hs
    have hb := sum_le_sum (s := (W.erase a).erase c) (g := fun _ => 1)
      (fun d hm => hd d (mem_of_mem_erase (mem_of_mem_erase hm)))
    simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hc', card_erase_of_mem ha] at hb
    change (W.card - 2 < 2 * edgeCount (induced B.leave W)) at hw
    omega
  have hr (a c : V) (ha : a ∈ W) (hc : c ∈ W) (hac : a ≠ c)
      (hxa : B.leave.Adj x a) (hxc : B.leave.Adj x c)
      (hall : (∃ w ∈ W, B.leave.Adj c w) ∨
      ∃ d p q, d ∉ U ∧ p ∉ U ∧ q ∉ U ∧ p ≠ q ∧ Leave B.blocks p d ∧ Leave B.blocks q d) :
      ∃ t : Finset V, Extends U B.blocks t ∧ PSTS.blockType U t = 1 := by
    have hna := mem_compl.mp ha
    have hnc := mem_compl.mp hc
    refine ⟨{a, x, c}, lemma_5_1 ⟨B, rfl⟩ hna hxU hnc hxa.symm hxc hac h0 h3 ?_, ?_⟩
    · rcases hall with ⟨w, hw, hadj⟩ | hh
      · exact Or.inl ⟨w, mem_compl.mp hw, hadj⟩
      · exact Or.inr hh
    · rw [AHM.blockType_eq_filter]
      have he : ({a, x, c} : Finset V).filter (· ∈ U) = {x} := by
        ext y
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hh⟩
          · exact (hna hh).elim
          · rfl
          · exact (hnc hh).elim
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hxU⟩
      have hh := congrArg Finset.card he
      rwa [card_singleton] at hh
  obtain ⟨t, ⟨D, ⟨C, hC⟩, hnD, hpro⟩, ht⟩ :
      ∃ t : Finset V, Extends U B.blocks t ∧ PSTS.blockType U t = 1 := by
    by_cases hc0 : ∃ w ∈ W, B.leave.Adj c w
    · exact hr a c ha hc hac hxa hxc (Or.inl hc0)
    by_cases ha0 : ∃ w ∈ W, B.leave.Adj a w
    · exact hr c a hc ha hac.symm hxc hxa (Or.inl ha0)
    push_neg at hc0 ha0
    exact hr a c ha hc hac hxa hxc (Or.inr (h4 a c ha hc hac ha0 hc0))
  have hsub : D ⊆ C.blocks := fun s hs => by rw [hC]; exact mem_insert_of_mem hs
  let D' : PSTS V := {
    blocks := D
    triple := fun _ h => C.triple (hsub h)
    pair_unique := fun _ _ _ _ hs ht hn hp hq hp' hq' =>
      C.pair_unique (hsub hs) (hsub ht) hn hp hq hp' hq' }
  have hrep : Repacking U B D' := profile_repacking hpro
  have ⟨hi, hj, hk⟩ := insert_type_one (B := D') hC hnD ht (hrep.induced_leave.trans hU)
  obtain ⟨_, _, hx'⟩ := hrep.edge_counts
  have hw' := repacking_compl_count hrep
  refine ⟨C, ?_, hi, ?_, hj.trans hx', hk.trans hw', ?_⟩
  · intro s hs hb
    rw [hC]
    exact mem_insert_of_mem ((hrep.blocks_inside hs).mpr hb)
  · intro s hs
    rw [hC] at hs
    rcases mem_insert.mp hs with rfl | hs
    · apply card_pos.mp
      unfold PSTS.blockType at ht
      have hcard : (s ∩ U).card = 1 := by
        convert ht using 2 <;> ext z <;> simp
      omega
    · exact hit_of_profile hpro h0 hs

  · have he : C.blocksOfType U 1 = insert t (D'.blocksOfType U 1) := by
      ext z
      simp only [PSTS.mem_blocksOfType, hC, mem_insert]
      change ((z = t ∨ z ∈ D) ∧ PSTS.blockType U z = 1) ↔
        z = t ∨ (z ∈ D ∧ PSTS.blockType U z = 1)
      constructor
      · rintro ⟨rfl | h, hz⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, hz⟩
      · rintro (rfl | ⟨h, hz⟩)
        · exact ⟨Or.inl rfl, ht⟩
        · exact ⟨Or.inr h, hz⟩
    rw [he, card_insert_of_notMem (fun h => hnD (PSTS.mem_blocksOfType.mp h).1), hrep.card_block_type]

/-- The iterative portion of Lemma 5.2, after the coloured seed has been built. -/
theorem trim_cross (U : Finset V) (hodd : (Fintype.card V - 1) % 2 = 1)
    (b : ℕ) (hb : (Uᶜ : Finset V).card - 2 < 2 * (b + 1)) (k : ℕ)
    (B : PSTS V) (hU : induced B.leave U = ⊥)
    (h0 : ∀ t ∈ B.blocks, (t ∩ U).Nonempty)
    (hx : edgeCount (cross B.leave U) = U.card + 2 * k)
    (hw : edgeCount (induced B.leave Uᶜ) = b + k) :
    ∃ C : PSTS V, (∀ t ⊆ U, t ∈ B.blocks → t ∈ C.blocks) ∧
      induced C.leave U = ⊥ ∧ (∀ t ∈ C.blocks, (t ∩ U).Nonempty) ∧
      edgeCount (cross C.leave U) = U.card ∧ edgeCount (induced C.leave Uᶜ) = b ∧
      (C.blocksOfType U 1).card = (B.blocksOfType U 1).card + k := by
  induction k generalizing B with
  | zero => exact ⟨B, fun _ _ h => h, hU, h0, by omega, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨D, he, hDU, hD0, hDx, hDw, hcount⟩ := trim_step U B hodd hU h0 (by omega) (by omega)
    obtain ⟨C, hf, hCU, hC0, hCx, hCw, hcount'⟩ := ih D hDU hD0 (by omega) (by omega)
    exact ⟨C, fun t ht hb => hf t ht (he t ht hb), hCU, hC0, hCx, hCw, by omega⟩

end Trim

section Seed

open BryantHorsley.Graph AHM
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 5.2: embed on the original points and `u−4` new points, with the prescribed leave. -/
theorem lemma_5_2 (A : PSTS V) (hu : 9 ≤ Fintype.card V)
    (hd : ∀ x, degree A.leave x ≤ Fintype.card V - 5)
    (he : 3 * Fintype.card V - 18 ≤ edgeCount A.leave) :
    let w := Fintype.card V - 4
    let U := Ucol V w
    ∃ C : PSTS (V ⊕ Fin w),
      (∀ t ∈ A.blocks, t.map (Function.Embedding.inl : V ↪ V ⊕ Fin w) ∈ C.blocks) ∧
      induced C.leave U = ⊥ ∧ edgeCount (cross C.leave U) = Fintype.card V ∧
      edgeCount (induced C.leave Uᶜ) = edgeCount A.leave + 10 - 2 * Fintype.card V ∧
      (C.blocksOfType U 1).card = Fintype.card V * (Fintype.card V - 5) / 2 - edgeCount A.leave := by
  classical
  let u := Fintype.card V
  let w := u - 4
  let U := Ucol V w
  let W := Uᶜ
  let f : V ↪ V ⊕ Fin w := Function.Embedding.inl
  have hw : w + 4 = u := by dsimp [w, u]; omega
  have hun : Fintype.card (V ⊕ Fin w) = u + w := by simp [u]
  have huimg : U = Finset.univ.map f := by
    ext z
    cases z <;> simp [U, Ucol, f]
  let g : Fin w ↪ V ⊕ Fin w := Function.Embedding.inr
  have hwimg : W = Finset.univ.map g := by
    ext z
    cases z <;> simp [W, U, Ucol, g]
  have hUc : U.card = u := by simp [huimg, u]
  have hWc : W.card = w := by simp [hwimg]
  have hmax : A.leave.maxDegree < w := by
    have hd' {x : V} : A.leave.degree x ≤ u - 5 := by
      simpa [Graph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, neighborsWithin] using hd x
    exact lt_of_le_of_lt (SimpleGraph.maxDegree_le_of_forall_degree_le A.leave (u - 5) (fun x => hd' (x := x))) (by omega)
  obtain ⟨κ⟩ := vizing_aux A.leave w hmax
  let M := mapPSTS A f
  let P := C0 A.leave κ
  have hdis (x y : V ⊕ Fin w) (hxy : x ≠ y) (hM : M.Covered x y) (hP : P.Covered x y) : False := by
    obtain ⟨a, b, rfl, rfl, hc⟩ := covered_map_range (B := A) (f := f) hM
    have hab : a ≠ b := fun eq => hxy (congrArg f eq)
    exact ((C0_cov_inl A.leave κ hab).mp hP).2 hc
  let B := unionPSTS M P hdis
  have hB_U : induced B.leave U = ⊥ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [huimg] at hx hy
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    change (f a ≠ f b ∧ ¬ B.Covered (f a) (f b)) ↔ False
    rw [iff_false]
    rintro ⟨hn, hcov⟩
    by_cases hA : A.Covered a b
    · exact hcov (covered_unionPSTS.mpr (Or.inl (covered_mapPSTS_iff.mpr hA)))
    · have hab : a ≠ b := fun eq => hn (congrArg f eq)
      exact hcov (covered_unionPSTS.mpr (Or.inr ((C0_cov_inl A.leave κ hab).mpr ⟨hab, hA⟩)))
  have hB_W : induced B.leave W = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [hwimg] at hx hy
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    change (g a ≠ g b ∧ ¬ B.Covered (g a) (g b)) ↔ _
    simp only [SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
    refine and_iff_left_of_imp (fun hn => ?_)
    intro hcov
    rcases covered_unionPSTS.mp hcov with hm | hp
    · obtain ⟨c, d, hc, _, _⟩ := covered_map_range (B := A) (f := f) hm
      have hbad : (Sum.inr a : V ⊕ Fin w) = Sum.inl c := hc
      contradiction
    · exact C_not_cov_inr (Repacking.refl U P) (fun h => hn (congrArg g h)) hp
  have h0 : ∀ t ∈ B.blocks, (t ∩ U).Nonempty := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := mem_mapPSTS.mp ht
      have hne : s.Nonempty := card_pos.mp (by rw [A.triple hs]; decide)
      obtain ⟨x, hx⟩ := hne
      exact ⟨f x, mem_inter.mpr ⟨mem_map.mpr ⟨x, hx, rfl⟩, inl_mem_Ucol⟩⟩
    · have ht2 := C_type (Repacking.refl U P) t ht
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (t.filter (· ∈ U)).card by exact ht2 ▸ (by decide))
      exact ⟨x, mem_inter.mpr (mem_filter.mp hx)⟩
  have hcount (c : Fin w) : (B.through (g c)).card = (P.through (g c)).card := by
    congr 1
    ext t
    simp only [PSTS.mem_through]
    constructor
    · rintro ⟨ht, hc⟩
      rcases mem_union.mp ht with ht | ht
      · obtain ⟨s, hs, rfl⟩ := mem_mapPSTS.mp ht
        obtain ⟨a, _, ha⟩ := mem_map.mp hc
        have he : (Sum.inl a : V ⊕ Fin w) = Sum.inr c := ha
        contradiction
      · exact ⟨ht, hc⟩
    · rintro ⟨ht, hc⟩
      exact ⟨mem_union_right _ ht, hc⟩
  have hsum : ∑ x ∈ W, (B.through x).card = edgeCount A.leave := by
    rw [hwimg, sum_map]
    change ∑ c : Fin w, (B.through (g c)).card = _
    simp_rw [hcount]
    exact C_sum (Repacking.refl U P)
  have hsumB : (∑ x ∈ W, degree B.leave x) + 2 * edgeCount A.leave = w * (u + w - 1) := by
    have H (x : V ⊕ Fin w) : degree B.leave x + 2 * (B.through x).card = u + w - 1 := by
      rw [B.leave_degree_add, hun]
    simpa only [sum_add_distrib, ← mul_sum, hsum, sum_const, nsmul_eq_mul, Nat.cast_id, hWc] using
      (sum_congr (s₁ := W) rfl (fun x _ => H x))
  have hsumW : 2 * edgeCount (induced B.leave W) = w * (w - 1) := by
    rw [hB_W, ← sum_degree]
    have hc : Fintype.card {x // x ∈ W} = w := (Fintype.card_coe W).trans hWc
    have H (x : {x // x ∈ W}) : degree (⊤ : SimpleGraph {x // x ∈ W}) x = w - 1 := by
      have hN : neighborsWithin (⊤ : SimpleGraph {x // x ∈ W}) univ x = univ.erase x := by
        ext y
        simp [ne_comm]
      unfold degree
      rw [hN, card_erase_of_mem (mem_univ _), card_univ, hc]
    simp [H, hWc]
  have hcross := sum_degrees_on B.leave W
  rw [cross_compl] at hcross
  have hdiff : w * (u + w - 1) = u * w + w * (w - 1) := by
    rw [show u + w - 1 = u + (w - 1) by omega, Nat.mul_add, Nat.mul_comm w u]
  have hseed : edgeCount (cross B.leave U) + 2 * edgeCount A.leave = u * w := by
    rw [hcross, hsumW, hdiff] at hsumB
    omega
  let k := edgeCount (induced B.leave W) - (edgeCount A.leave + 10 - 2 * u)
  have hpoly : w * (w - 1) + 5 * u = u * w + 20 := by
    have hwu : 5 ≤ w := by omega
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hwu
    rw [show u = w + 4 by omega, hz, show 5 + z - 1 = 4 + z by omega]
    ring
  have hodd : (Fintype.card (V ⊕ Fin w) - 1) % 2 = 1 := by rw [hun]; omega
  have hlow : U.card ≤ edgeCount (cross B.leave U) := by
    rw [cross_count]
    have aux (x : V ⊕ Fin w) (hx : x ∈ U) : 1 ≤ degree (cross B.leave U) x := by
      rw [cross_degree_eq B U hB_U hx]
      have hh := B.leave_degree_parity x
      omega
    simpa using sum_le_sum aux
  have hb : W.card - 2 < 2 * ((edgeCount A.leave + 10 - 2 * u) + 1) := by omega
  obtain ⟨C, hCB, hCU, _, hCx, hCw, hcount'⟩ := trim_cross U hodd _ hb k B hB_U h0
    (by dsimp [k]; omega)
    (by change edgeCount (induced B.leave W) = _; dsimp [k]; omega)
  have hmixed : (B.blocksOfType U 1).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, htype⟩ := PSTS.mem_blocksOfType.mp ht
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨s, hs, rfl⟩ := mem_mapPSTS.mp ht
      have hsub : s.map f ⊆ U := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := mem_map.mp hz
        exact inl_mem_Ucol
      have ht : s.map f ∈ M.blocks := mem_mapPSTS.mpr ⟨s, hs, rfl⟩
      have hh : PSTS.blockType U (s.map f) = 3 := (PSTS.type_three ht).mpr hsub
      rw [htype] at hh
      omega
    · have hh := C_type (Repacking.refl U P) t ht
      rw [← blockType_eq_filter] at hh
      change PSTS.blockType U t = 2 at hh
      rw [htype] at hh
      omega
  have hk : (C.blocksOfType U 1).card = k := by omega
  have hkc : u * (u - 5) = u * w - u := by
    have hh : w = (u - 5) + 1 := by omega
    conv_rhs => rw [hh, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  have hk' : k = u * (u - 5) / 2 - edgeCount A.leave := by
    rw [hkc]
    dsimp [k]
    omega
  refine ⟨C, ?_, hCU, hCx.trans hUc, hCw, hk.trans hk'⟩
  intro t ht
  apply hCB
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact inl_mem_Ucol
  · exact mem_union_left _ (mem_mapPSTS.mpr ⟨t, ht, rfl⟩)

end Seed

section Cubic

open BryantHorsley.Graph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 5.4 up to the component switches: the degrees can already be put in
    their final form. -/
theorem cubic_degrees (U : Finset V) (B : PSTS V)
    (hu : 7 ≤ U.card) (hw : (Uᶜ : Finset V).card + 4 = U.card)
    (hU : induced B.leave U = ⊥)
    (hx : edgeCount (cross B.leave U) = U.card + 2)
    (hW : edgeCount (induced B.leave Uᶜ) = U.card - 7) :
    ∃ C : PSTS V, Repacking U B C ∧ (∀ y ∉ U, degree C.leave y = 3) ∧
      ∃ a ∈ U, degree C.leave a = 3 ∧ ∀ x ∈ U, x ≠ a → degree C.leave x = 1 := by
  obtain ⟨C, hrep, hbal⟩ := PSTS.exists_balanced_repacking U B
  let W := Uᶜ
  have hcard : Fintype.card V = U.card + W.card := by
    simpa [W] using (Finset.card_add_card_compl U).symm
  have hodd (x : V) : degree C.leave x % 2 = 1 := by
    rw [C.leave_degree_parity, hcard]
    change W.card + 4 = U.card at hw
    omega
  have ⟨_, _, hx'⟩ := hrep.edge_counts
  have hW' := repacking_compl_count hrep
  have hsumW : ∑ y ∈ W, degree C.leave y = 3 * W.card := by
    have H := sum_degrees_on C.leave W
    change W.card + 4 = U.card at hw
    change edgeCount (induced B.leave W) = U.card - 7 at hW
    change edgeCount (induced C.leave W) = edgeCount (induced B.leave W) at hW'
    rw [hW', hW] at H
    have hc : cross C.leave W = cross C.leave U := cross_compl C.leave U
    rw [hc, hx', hx] at H
    omega
  have hthree (y : V) (hy : y ∈ W) : degree C.leave y = 3 := by
    have hs : degree C.leave y + ∑ z ∈ W.erase y, degree C.leave z = 3 * W.card :=
      (add_sum_erase W _ hy).trans hsumW
    have hy' := mem_compl.mp hy
    have hsc := card_erase_add_one hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · have hh (z : V) (hz : z ∈ W.erase y) : degree C.leave z ≤ 3 := by
        have hb := hbal (mem_compl.mp (mem_of_mem_erase hz)) hy'
        have hh := hodd y
        omega
      have he := sum_le_sum hh
      simp at he
      have hh := hodd y
      omega
    · have hh (z : V) (hz : z ∈ W.erase y) : 3 ≤ degree C.leave z := by
        have hb := (hbal hy' (mem_compl.mp (mem_of_mem_erase hz)))
        have hh := hodd y
        omega
      have he := sum_le_sum hh
      simp at he
      have hh := hodd y
      omega
  refine ⟨C, hrep, fun y hy => hthree y (mem_compl.mpr hy), ?_⟩
  have hsumU : ∑ x ∈ U, degree C.leave x = U.card + 2 := by
    rw [← hx, ← hx', cross_count]
    exact sum_congr rfl (fun x hx => (cross_degree_eq C U (hrep.induced_leave.trans hU) hx).symm)
  obtain ⟨a, ha, ha3⟩ : ∃ a ∈ U, 1 < degree C.leave a := by
    by_contra h
    push_neg at h
    have he := sum_le_sum h
    simp at he
    omega
  have hs : degree C.leave a + ∑ x ∈ U.erase a, degree C.leave x = U.card + 2 :=
    (add_sum_erase U _ ha).trans hsumU
  have hl (x : V) (_ : x ∈ U.erase a) : 1 ≤ degree C.leave x := by
    have := hodd x
    omega
  have hb := sum_le_sum hl
  simp at hb
  have hca := card_erase_add_one ha
  have ha3' := hodd a
  have he : degree C.leave a = 3 := by omega
  refine ⟨a, ha, he, ?_⟩
  intro x hx hxa
  have hx' : x ∈ U.erase a := mem_erase.mpr ⟨hxa, hx⟩
  have hs' := (add_sum_erase (U.erase a) (degree C.leave) hx')
  rw [← hs'] at hs
  have hl' (y : V) (_ : y ∈ (U.erase a).erase x) : 1 ≤ degree C.leave y := by
    have := hodd y
    omega
  have hb' := sum_le_sum hl'
  simp at hb'
  have hcx := card_erase_add_one hx'
  have := hodd x
  omega

open SimpleGraph hiding degree

private theorem adj_of_pos_degree {G : SimpleGraph V} {x : V} (h : 0 < degree G x) :
    ∃ y, G.Adj x y := by
  obtain ⟨y, hy⟩ := card_pos.mp h
  exact ⟨y, (mem_neighborsWithin.mp hy).2⟩

private theorem exits_component (B : PSTS V) {a b : V}
    (hab : ¬ B.leave.Reachable a b) (ha : degree B.leave a = 3) :
    ∃ s t, s ≠ t ∧ s ≠ a ∧ s ≠ b ∧ t ≠ a ∧ t ≠ b ∧
      B.leave.Adj s a ∧ B.leave.Adj t b ∧
      ∀ x y, x ≠ a → x ≠ b →
        ((B.switchFrom a b s).leave.Adj x y ↔ (by
          letI : DecidableEq V := Classical.decEq V
          exact if x = s ∨ x = t then B.leave.Adj x (PSTS.switchPerm a b y)
          else B.leave.Adj x y)) := by
  classical
  let G := B.alternatingGraph a b
  let N := neighborsWithin B.leave univ a
  have hN : N.card = 3 := ha
  have hm (x : V) : x ∈ N ↔ B.leave.Adj x a := by
    simp only [N, mem_neighborsWithin, mem_univ, true_and]
    exact B.leave.adj_comm a x
  have hne : a ≠ b := fun e => hab (e ▸ Reachable.refl a)
  have hna (x : V) (hx : x ∈ N) : x ≠ a := ((hm x).mp hx).ne
  have hnb (x : V) (hx : x ∈ N) : x ≠ b := fun e => hab (e ▸ ((hm x).mp hx).symm.reachable)
  have hmissing (x : V) (hx : x ∈ N) : ¬ B.leave.Adj x b := fun h =>
    hab (((hm x).mp hx).symm.reachable.trans h.reachable)
  by_contra hno
  have partner (x : V) (hx : x ∈ N) : ∃ y ∈ N, y ≠ x ∧
      (∀ z, (G.Reachable x z ∧ degree G z = 1) ↔ z = x ∨ z = y) := by
    obtain ⟨y, hyx, hya, hyb, hy, hend, hsw⟩ :=
      PSTS.switchFrom_endpoint_rule hne (hna x hx) (hnb x hx) ((hm x).mp hx) (hmissing x hx)
    have hyb' : ¬ B.leave.Adj y b := fun hb =>
      hno ⟨x, y, hyx.symm, hna x hx, hnb x hx, hya, hyb, (hm x).mp hx, hb, hsw⟩
    exact ⟨y, (hm y).mpr (hy.mpr hyb'), hyx, hend⟩
  obtain ⟨p, q, r, hpq, hpr, hqr, hNset⟩ := card_eq_three.mp hN
  have hmem (x : V) : x ∈ N ↔ x = p ∨ x = q ∨ x = r := by rw [hNset]; simp
  obtain ⟨y, hy, hyp, hpy⟩ := partner p ((hmem p).mpr (Or.inl rfl))
  have merge (v z : V) (hv : v ∈ N) (hz : z ∈ N) (hyv : y = v)
      (hzp : z ≠ p) (hzv : z ≠ v)
      (hall : ∀ t ∈ N, t = p ∨ t = v ∨ t = z) : False := by
    obtain ⟨t, ht, htz, hzt⟩ := partner z hz
    have htz' := (hzt t).mpr (Or.inr rfl)
    have hd := (hzt z).mpr (Or.inl rfl)
    have hvp := (hpy v).mpr (Or.inr hyv.symm)
    have hz' : G.Reachable p z := by
      rcases hall t ht with rfl | ht
      · exact htz'.1.symm
      · have : t = v := ht.resolve_right htz
        rw [this] at htz'
        exact hvp.1.trans htz'.1.symm
    exact ((hpy z).mp ⟨hz', hd.2⟩).elim hzp (fun e => hzv (e.trans hyv))
  rcases (hmem y).mp hy with h | h | h
  · exact hyp h
  · exact merge q r ((hmem q).mpr (Or.inr (Or.inl rfl))) ((hmem r).mpr (Or.inr (Or.inr rfl)))
      h hpr.symm hqr.symm (fun t ht => (hmem t).mp ht)
  · exact merge r q ((hmem r).mpr (Or.inr (Or.inr rfl))) ((hmem q).mpr (Or.inr (Or.inl rfl)))
      h hpq.symm hqr (fun t ht => ((hmem t).mp ht).imp_right Or.symm)

private noncomputable def reachPairs (G : SimpleGraph V) : Finset (V × V) := by
  classical exact univ.filter (fun p => G.Reachable p.1 p.2)

private theorem mem_reachPairs {G : SimpleGraph V} {x y : V} :
    (x, y) ∈ reachPairs G ↔ G.Reachable x y := by classical simp [reachPairs]

private theorem reconnect (B : PSTS V) {a b s t : V}
    (hab : ¬ B.leave.Reachable a b) (hst : s ≠ t) (hsa : s ≠ a) (hsb : s ≠ b)
    (hta : t ≠ a) (htb : t ≠ b) (has : B.leave.Adj s a) (hbt : B.leave.Adj t b)
    (hbridge : ¬ B.leave.IsBridge s(a, s))
    (hsw : ∀ x y, x ≠ a → x ≠ b →
        ((B.switchFrom a b s).leave.Adj x y ↔ (by
          letI : DecidableEq V := Classical.decEq V
          exact if x = s ∨ x = t then B.leave.Adj x (PSTS.switchPerm a b y)
          else B.leave.Adj x y))) :
    (∀ x, degree (B.switchFrom a b s).leave x = degree B.leave x) ∧
    (reachPairs B.leave).card < (reachPairs (B.switchFrom a b s).leave).card := by
  classical
  let C := B.switchFrom a b s
  have hne := fun e : a = b => hab (e ▸ Reachable.refl a)
  have hat : ¬ B.leave.Adj a t := fun h => hab (h.reachable.trans hbt.reachable)
  have hbs : ¬ B.leave.Adj b s := fun h => hab (has.symm.reachable.trans h.symm.reachable)
  have add1 : C.leave.Adj a t := by
    apply Adj.symm
    exact (hsw t a hta htb).mpr (by simpa [PSTS.switchPerm_left])
  have add2 : C.leave.Adj b s := by
    apply Adj.symm
    exact (hsw s b hsa hsb).mpr (by simpa [PSTS.switchPerm_right])
  have same (x y : V) (hxy : B.leave.Adj x y) (hA : s(x,y) ≠ s(a,s)) (hB : s(x,y) ≠ s(b,t)) :
      C.leave.Adj x y := by
    have key (x y : V) (hx : x ≠ a) (hx' : x ≠ b) (hxy : B.leave.Adj x y)
        (hA : s(x,y) ≠ s(a,s)) (hB : s(x,y) ≠ s(b,t)) : C.leave.Adj x y := by
      apply (hsw x y hx hx').mpr
      by_cases hy : y = a
      · subst y
        have hxs : x ≠ s := fun e => hA (e ▸ Sym2.eq_swap)
        have hxt : x ≠ t := fun e => hat (e ▸ hxy.symm)
        simpa only [hxs, hxt, or_self, ite_eq_right (show ¬ False from not_false)] using hxy
      by_cases hy' : y = b
      · subst y
        have hxs : x ≠ s := fun e => hbs (e ▸ hxy.symm)
        have hxt : x ≠ t := fun e => hB (e ▸ Sym2.eq_swap)
        simpa only [hxs, hxt, or_self, ite_eq_right (show ¬ False from not_false)] using hxy
      simpa only [PSTS.switchPerm_fixed hy hy', ite_self] using hxy
    by_cases hx : x = a ∨ x = b
    · have hy : y ≠ a ∧ y ≠ b := by
        rcases hx with rfl | rfl
        · exact ⟨hxy.ne.symm, fun e => hab (e ▸ hxy.reachable)⟩
        · exact ⟨fun e => hab (e ▸ hxy.symm.reachable), hxy.ne.symm⟩
      exact (key y x hy.1 hy.2 hxy.symm (fun e => hA (Sym2.eq_swap.trans e))
        (fun e => hB (Sym2.eq_swap.trans e))).symm
    · push_neg at hx
      exact key x y hx.1 hx.2 hxy hA hB
  have old1 : C.leave.Reachable a s := by
    have hr := (not_not.mp (mt isBridge_iff.mpr hbridge) :
      (B.leave.deleteEdges {s(a, s)}).Reachable a s)
    obtain ⟨p⟩ := hr
    have walk (x y : V) (p : (B.leave.deleteEdges {s(a,s)}).Walk x y)
        (hx : B.leave.Reachable a x) : C.leave.Reachable x y := by
      induction p with
      | nil => exact Reachable.refl _
      | @cons x z y h _ ih =>
        obtain ⟨h', hne'⟩ := deleteEdges_adj.mp h
        have hbb : s(x,z) ≠ s(b,t) := by
          intro he
          rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hab hx
          · exact hab (hx.trans hbt.reachable)
        exact (same x z h' (by simpa using hne') hbb).reachable.trans (ih (hx.trans h'.reachable))
    exact walk a s p (Reachable.refl _)
  have old2 : C.leave.Reachable b t := add2.reachable.trans (old1.symm.trans add1.reachable)
  have preserves (x y : V) (hxy : B.leave.Adj x y) : C.leave.Reachable x y := by
    by_cases e : s(x,y) = s(a,s)
    · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact old1
      · exact old1.symm
    by_cases f : s(x,y) = s(b,t)
    · rcases Sym2.eq_iff.mp f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact old2
      · exact old2.symm
    exact (same x y hxy e f).reachable
  refine ⟨?_, card_lt_card ?_⟩
  · intro x
    by_cases hx : x = a ∨ x = b
    · have mapN : neighborsWithin C.leave univ x =
          (neighborsWithin B.leave univ x).map (Equiv.swap s t).toEmbedding := by
        ext y
        simp only [mem_neighborsWithin, mem_univ, true_and, mem_map]
        have map_iff : (∃ z, B.leave.Adj x z ∧ Equiv.swap s t z = y) ↔
            B.leave.Adj x (Equiv.swap s t y) := by
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa using hz
          · intro hz; exact ⟨_, hz, Equiv.swap_apply_self _ _ _⟩
        change C.leave.Adj x y ↔ (∃ z, B.leave.Adj x z ∧ Equiv.swap s t z = y)
        rw [map_iff]
        by_cases hys : y = s
        · subst y
          rw [Equiv.swap_apply_left]
          rcases hx with hx | hx <;> subst x
          · exact iff_of_false (fun hh => by
              have hh' := (hsw s a hsa hsb).mp hh.symm
              rw [if_pos (Or.inl rfl), PSTS.switchPerm_left] at hh'
              exact hbs hh'.symm) hat
          · exact iff_of_true add2 hbt.symm
        by_cases hyt : y = t
        · subst y
          rw [Equiv.swap_apply_right]
          rcases hx with hx | hx <;> subst x
          · exact iff_of_true add1 has.symm
          · exact iff_of_false (fun hh => by
              have hh' := (hsw t b hta htb).mp hh.symm
              rw [if_pos (Or.inr rfl), PSTS.switchPerm_right] at hh'
              exact hat hh'.symm) hbs
        rw [Equiv.swap_apply_of_ne_of_ne hys hyt]
        by_cases hya : y = a
        · subst y
          rcases hx with hx | hx <;> subst x
          · simp
          · exact (C.leave.adj_comm b a).trans ((PSTS.switchFrom_leave_colors (B := B) (a := a) (b := b) s).trans (B.leave.adj_comm a b))
        by_cases hyb : y = b
        · subst y
          rcases hx with hx | hx <;> subst x
          · exact PSTS.switchFrom_leave_colors (B := B) (a := a) (b := b) s
          · simp
        exact (C.leave.adj_comm x y).trans ((hsw y x hya hyb).trans (by
          rw [if_neg (not_or.mpr ⟨hys, hyt⟩)]
          exact B.leave.adj_comm y x))
      change (neighborsWithin C.leave univ x).card = _
      rw [mapN, card_map]
      rfl
    · push_neg at hx
      exact PSTS.switch_degree_outside (B.alternating_closed a b s) hx.1 hx.2
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hxy
      obtain ⟨p⟩ := mem_reachPairs.mp hxy
      apply mem_reachPairs.mpr
      clear hxy
      induction p with
      | nil => exact Reachable.refl _
      | cons h _ ih => exact (preserves _ _ h).trans ih
    · intro he
      have hm : (a, t) ∈ reachPairs C.leave := mem_reachPairs.mpr add1.reachable
      rw [← he] at hm
      exact hab ((mem_reachPairs.mp hm).trans hbt.reachable)



private theorem not_two_of_three (G : SimpleGraph V) {x : V} (hx : degree G x = 3) :
    ¬ G.lineGraph.Colorable 2 := by
  rintro ⟨κ⟩
  let N := neighborsWithin G univ x
  let col (y : {y // y ∈ N}) : Fin 2 :=
    κ ⟨s(x, y.val), G.mem_edgeSet.mpr (mem_neighborsWithin.mp y.property).2⟩
  have hinj : Function.Injective col := by
    intro y z he
    by_contra h
    have hne : y.val ≠ z.val := fun e => h (Subtype.ext e)
    have he' : s(x, y.val) ≠ s(x, z.val) := by
      intro e
      rcases Sym2.eq_iff.mp e with e | e
      · exact hne e.2
      · exact (mem_neighborsWithin.mp z.property).2.ne e.1
    exact κ.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun e => he' (congrArg Subtype.val e), x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) he
  have hc := Fintype.card_le_of_injective col hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hc
  change N.card = 3 at hx
  omega

/-- Lemma 5.4. Merge components in the full leave; the degree-one old points
    do not need to be removed or handled by a separate colouring extension. -/
theorem lemma_5_4 (U : Finset V) (B : PSTS V)
    (hu : 7 ≤ U.card) (hw : (Uᶜ : Finset V).card + 4 = U.card)
    (hU : induced B.leave U = ⊥)
    (hx : edgeCount (cross B.leave U) = U.card + 2)
    (hW : edgeCount (induced B.leave Uᶜ) = U.card - 7) :
    ∃ D : PSTS V, Repacking U B D ∧ (∀ y ∉ U, degree D.leave y = 3) ∧
      D.leave.lineGraph.Colorable 3 ∧ ¬ D.leave.lineGraph.Colorable 2 := by
  classical
  obtain ⟨C, hrep, h3, a₀, ha₀, hd₀, h1⟩ := cubic_degrees U B hu hw hU hx hW
  let rank (D : PSTS V) := Fintype.card (V × V) - (reachPairs D.leave).card
  have hcnt : edgeCount B.leave + 1 = Fintype.card V := by
    have hc := card_add_card_compl U
    have hs := edge_split B.leave U
    rw [hU, hx, hW] at hs
    have hzero : edgeCount (⊥ : SimpleGraph {x // x ∈ U}) = 0 := by
      rw [edgeCount_eq_natCard]
      simp
    omega
  have houtside : ∃ x, x ∉ U := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (Uᶜ : Finset V).card by omega)
    exact ⟨x, mem_compl.mp hx⟩
  suffices aux : ∀ n (C : PSTS V), rank C = n → Repacking U B C →
      (∀ y ∉ U, degree C.leave y = 3) → degree C.leave a₀ = 3 →
      (∀ x ∈ U, x ≠ a₀ → degree C.leave x = 1) →
      ∃ D : PSTS V, Repacking U B D ∧ (∀ y ∉ U, degree D.leave y = 3) ∧
        D.leave.lineGraph.Colorable 3 from by
    obtain ⟨D, hD, hD3, hc⟩ := aux (rank C) C rfl hrep h3 hd₀ h1
    obtain ⟨x, hx⟩ := houtside
    exact ⟨D, hD, hD3, hc, not_two_of_three D.leave (hD3 x hx)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C hn hrep h3 hd₀ h1
    by_cases hc : C.leave.lineGraph.Colorable 3
    · exact ⟨C, hrep, h3, hc⟩
    have hdeg (x : V) : C.leave.degree x ≤ 3 := by
      have hd : degree C.leave x ≤ 3 := by
        by_cases hx : x ∈ U
        · by_cases he : x = a₀
          · simpa [he, hd₀]
          · rw [h1 x hx he]; decide
        · rw [h3 x hx]
      simpa [Graph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, neighborsWithin] using hd
    obtain ⟨a, b, hab, ha, hb⟩ := BryantHorsley.lemma_5_3 C.leave hdeg hc
    obtain ⟨a, ha, hda, hbr⟩ : ∃ a ∉ U, degree C.leave a = 3 ∧
        ∀ s, C.leave.Adj a s → ¬ C.leave.IsBridge s(a,s) := by
      have outside (x : V) (hx : x ≠ a₀) (hd : C.leave.degree x = 3) : x ∉ U := by
        intro hxU
        have h := h1 x hxU hx
        have eq : degree C.leave x = C.leave.degree x := by
          simp [Graph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, neighborsWithin]
        rw [eq, hd] at h
        omega
      by_cases h : a = a₀
      · have hout := outside b (by intro e; exact hab (h.trans e.symm)) hb.1
        exact ⟨b, hout, h3 b hout, hb.2⟩
      · have hout := outside a h ha.1
        exact ⟨a, hout, h3 a hout, ha.2⟩
    have hnon : ¬ C.leave.Connected := by
      intro hcon
      have hN : Nat.card C.leave.edgeSet + 1 = Nat.card V := by
        rw [← edgeCount_eq_natCard, Nat.card_eq_fintype_card]
        have hB := B.leave_edge_add
        have hC := C.leave_edge_add
        have hcard := hrep.card_blocks
        omega
      have htree := isTree_iff_connected_and_card.mpr ⟨hcon, hN⟩
      obtain ⟨s, hs⟩ := adj_of_pos_degree (G := C.leave) (x := a) (by omega)
      exact hbr s hs (isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic hs)
    obtain ⟨b, hb, hab⟩ : ∃ b ∉ U, ¬ C.leave.Reachable a b := by
      obtain ⟨v, hv⟩ : ∃ v, ¬ C.leave.Reachable a v := by
        by_contra h
        push_neg at h
        exact hnon ((connected_iff_exists_forall_reachable C.leave).mpr ⟨a, h⟩)
      by_cases hvU : v ∈ U
      · have hd : 0 < degree C.leave v := by
          by_cases e : v = a₀
          · rw [e, hd₀]; decide
          · rw [h1 v hvU e]; decide
        obtain ⟨b, hb⟩ := adj_of_pos_degree hd
        have hbU : b ∉ U := by
          intro hu
          have h : (induced C.leave U).Adj ⟨v, hvU⟩ ⟨b, hu⟩ := hb
          rw [hrep.induced_leave, hU] at h
          exact h
        exact ⟨b, hbU, fun h => hv (h.trans hb.symm.reachable)⟩
      · exact ⟨v, hvU, hv⟩
    obtain ⟨s, t, hst, hsa, hsb, hta, htb, hs, ht, hsw⟩ := exits_component C hab hda
    obtain ⟨hdeg', hmore⟩ := reconnect C hab hst hsa hsb hta htb hs ht (hbr s hs.symm) hsw
    have hlt : rank (C.switchFrom a b s) < n := by
      have hle := card_le_univ (s := reachPairs (C.switchFrom a b s).leave)
      dsimp [rank] at hn ⊢
      omega
    exact ih _ hlt _ rfl (hrep.trans (C.switchFrom_repacking ha hb s))
      (fun y hy => (hdeg' y).trans (h3 y hy)) ((hdeg' a₀).trans hd₀)
      (fun x hx hn => (hdeg' x).trans (h1 x hx hn))

end Cubic

section SmallOrders

open BryantHorsley.Graph
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem count_across_comm (G : SimpleGraph V) (X Y : Finset V) :
    (∑ x ∈ X, (neighborsWithin G Y x).card) = ∑ y ∈ Y, (neighborsWithin G X y).card := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := X) (t := Y) G.Adj
  simp only [bipartiteAbove, bipartiteBelow] at h
  have eq (S : Finset V) (x : V) : neighborsWithin G S x = S.filter (G.Adj x) := by
    ext z
    simp
  simp_rw [eq]
  simpa only [G.adj_comm] using h

private theorem disjoint_neighborhoods {G : SimpleGraph V}
    (ht : ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → False)
    {a b : V} (hab : G.Adj a b) :
    Disjoint (neighborsWithin G univ a) (neighborsWithin G univ b) :=
  disjoint_left.mpr (fun _ hx hy => ht hab (mem_neighborsWithin.mp hy).2 (mem_neighborsWithin.mp hx).2.symm)

private theorem independent_neighborhood {G : SimpleGraph V}
    (ht : ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → False)
    {a x y : V} (hx : x ∈ neighborsWithin G univ a) (hy : y ∈ neighborsWithin G univ a) :
    ¬ G.Adj x y := fun h => ht (mem_neighborsWithin.mp hx).2 h (mem_neighborsWithin.mp hy).2.symm

private theorem degree_outside_independent {G : SimpleGraph V} {X : Finset V}
    (h : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) {x : V} (hx : x ∈ X) :
    degree G x = (neighborsWithin G Xᶜ x).card := by
  unfold degree
  congr 1
  ext y
  simp only [mem_neighborsWithin, mem_univ, true_and, mem_compl]
  exact ⟨fun hy => ⟨fun hy' => h x hx y hy' hy, hy⟩, And.right⟩

private theorem count_neighbors_insert (G : SimpleGraph V) {X : Finset V} {z : V} (hz : z ∉ X)
    (x : V) : (neighborsWithin G (insert z X) x).card =
      (neighborsWithin G X x).card + (by classical exact if G.Adj z x then 1 else 0) := by
  classical
  by_cases ha : G.Adj z x
  · have eq : neighborsWithin G (insert z X) x = insert z (neighborsWithin G X x) := by
      ext y
      simp only [mem_neighborsWithin, mem_insert]
      exact ⟨fun ⟨hy, hadj⟩ => hy.elim Or.inl (fun h => Or.inr ⟨h, hadj⟩),
        fun h => h.elim (fun e => ⟨Or.inl e, e ▸ ha.symm⟩) (fun ⟨h₁, h₂⟩ => ⟨Or.inr h₁, h₂⟩)⟩
    rw [eq, card_insert_of_notMem (fun h => hz (mem_neighborsWithin.mp h).1), if_pos ha]
  · have eq : neighborsWithin G (insert z X) x = neighborsWithin G X x := by
      ext y
      simp only [mem_neighborsWithin, mem_insert]
      constructor
      · rintro ⟨rfl | h, hy⟩
        · exact (ha hy.symm).elim
        · exact ⟨h, hy⟩
      · exact fun ⟨h, hy⟩ => ⟨Or.inr h, hy⟩
    rw [eq, if_neg ha, add_zero]

/-- The order-nine exclusion in the easy exercise in Lemma 5.5. -/
theorem not_four_regular_nine (G : SimpleGraph V) (hn : Fintype.card V = 9)
    (ht : ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → False)
    (hd : ∀ x, degree G x = 4) : False := by
  classical
  have hv : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := hv
  obtain ⟨b, hab⟩ := adj_of_pos_degree (G := G) (x := a) (by rw [hd]; decide)
  let X := neighborsWithin G univ a
  let Y := neighborsWithin G univ b
  have hx : X.card = 4 := hd a
  have hy : Y.card = 4 := hd b
  have hdj : Disjoint X Y := disjoint_neighborhoods ht hab
  have hcard : ((X ∪ Y)ᶜ : Finset V).card = 1 := by
    have h := card_add_card_compl (X ∪ Y)
    rw [card_union_of_disjoint hdj, hx, hy, hn] at h
    omega
  obtain ⟨z, hz⟩ := card_eq_one.mp hcard
  have hzX : z ∉ X := by
    have h : z ∈ (X ∪ Y)ᶜ := by rw [hz]; simp
    exact fun h' => mem_compl.mp h (mem_union_left _ h')
  have hzY : z ∉ Y := by
    have h : z ∈ (X ∪ Y)ᶜ := by rw [hz]; simp
    exact fun h' => mem_compl.mp h (mem_union_right _ h')
  have partition (X Y : Finset V) (hdj : Disjoint X Y) (hz : (X ∪ Y)ᶜ = {z}) : Xᶜ = insert z Y := by
    ext v
    have h : v ∉ X ∪ Y ↔ v = z := by rw [← mem_compl, hz, mem_singleton]
    simp only [mem_union, not_or] at h
    simp only [mem_compl, mem_insert]
    have hy : v ∈ Y → v ∉ X := fun hv hx => disjoint_left.mp hdj hx hv
    tauto
  have hX := partition X Y hdj hz
  have hY := partition Y X hdj.symm (by rwa [union_comm])
  have hs (S T : Finset V) (hS : Sᶜ = insert z T) (hcard : S.card = 4) (hzT : z ∉ T)
      (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      (∑ x ∈ S, (neighborsWithin G T x).card) + (neighborsWithin G S z).card = 16 := by
    have h (x : V) (hx : x ∈ S) :
        (neighborsWithin G T x).card + (if G.Adj z x then 1 else 0) = 4 := by
      rw [← count_neighbors_insert G hzT, ← hS, ← degree_outside_independent hind hx, hd]
    have hh := sum_congr (s₁ := S) rfl (fun x hx => h x hx)
    have he : neighborsWithin G S z = S.filter (G.Adj z) := by ext; simp
    rw [sum_add_distrib, ← card_filter, ← he] at hh
    simpa [hcard] using hh
  have hsX := hs X Y hX hx hzY (fun x hx y hy => independent_neighborhood ht hx hy)
  have hsY := hs Y X hY hy hzX (fun x hx y hy => independent_neighborhood ht hx hy)
  rw [count_across_comm G X Y] at hsX
  have hZ : (neighborsWithin G X z).card + (neighborsWithin G Y z).card = 4 := by
    have hN : neighborsWithin G univ z = neighborsWithin G X z ∪ neighborsWithin G Y z := by
      ext x
      simp only [mem_neighborsWithin, mem_univ, true_and, mem_union]
      constructor
      · intro hzx
        have hx : x ∈ X ∪ Y := by
          by_contra hx
          have hm : x ∈ (X ∪ Y)ᶜ := mem_compl.mpr hx
          rw [hz, mem_singleton] at hm
          exact hzx.ne hm.symm
        exact (mem_union.mp hx).elim (fun h => Or.inl ⟨h, hzx⟩) (fun h => Or.inr ⟨h, hzx⟩)
      · tauto
    have hdis : Disjoint (neighborsWithin G X z) (neighborsWithin G Y z) :=
      disjoint_left.mpr (fun x hx hy => disjoint_left.mp hdj (mem_neighborsWithin.mp hx).1
        (mem_neighborsWithin.mp hy).1)
    rw [← card_union_of_disjoint hdis, ← hN]
    exact hd z
  have hZx : (neighborsWithin G X z).card = 2 := by omega
  have hZy : (neighborsWithin G Y z).card = 2 := by omega
  obtain ⟨x, hxz⟩ := card_pos.mp (show 0 < (neighborsWithin G X z).card by omega)
  obtain ⟨hxX, hzx⟩ := mem_neighborsWithin.mp hxz
  have hN : neighborsWithin G univ x ⊆ insert z (Y \ neighborsWithin G Y z) := by
    intro y hxy
    have ha := (mem_neighborsWithin.mp hxy).2
    have hm : y ∈ Xᶜ := mem_compl.mpr (fun hy => independent_neighborhood ht hxX hy ha)
    rw [hX] at hm
    rcases mem_insert.mp hm with rfl | hy
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy, fun hn => ht hzx ha (mem_neighborsWithin.mp hn).2.symm⟩)
  have hle := card_le_card hN
  rw [card_insert_of_notMem (fun h => hzY (mem_sdiff.mp h).1),
    card_sdiff_of_subset (fun _ h => (mem_neighborsWithin.mp h).1), hy, hZy] at hle
  change degree G x ≤ 4 - 2 + 1 at hle
  have := hd x
  omega

/-- The order-ten exclusion in the easy exercise in Lemma 5.5. -/
theorem not_odd_subfive_ten (G : SimpleGraph V) (hn : Fintype.card V = 10)
    (ht : ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → False)
    (hd : ∀ x, degree G x ≤ 5 ∧ degree G x % 2 = 1)
    (he : edgeCount G = 24) : False := by
  classical
  have hs : ∑ x, degree G x = 48 := by rw [sum_degree, he]
  obtain ⟨z, hz⟩ : ∃ z, degree G z < 5 := by
    by_contra h
    push_neg at h
    have hle := sum_le_sum (s := univ) (f := fun _ => 5) (fun x _ => h x)
    simp [hn, hs] at hle
  have hR : ∀ x, x ≠ z → degree G x = 5 := by
    intro x hx
    by_contra h
    have hx' : x ∈ (univ : Finset V).erase z := mem_erase.mpr ⟨hx, mem_univ _⟩
    have hsz := (add_sum_erase univ (degree G) (mem_univ z)).trans hs
    have hsx := add_sum_erase (univ.erase z) (degree G) hx'
    rw [← hsx] at hsz
    have he' := sum_le_sum (s := (univ.erase z).erase x) (g := fun _ => 5)
      (fun v _ => (hd v).1)
    simp only [sum_const, smul_eq_mul, card_erase_of_mem hx', card_erase_of_mem (mem_univ z),
      card_univ, hn] at he'
    have hxdeg := hd x
    have hzdeg := hd z
    omega
  have hv : (univ.erase z : Finset V).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ z), card_univ, hn]
    decide
  obtain ⟨a, ha⟩ := hv
  have hda := hR a (mem_erase.mp ha).1
  obtain ⟨b, hbz, hab⟩ : ∃ b, b ≠ z ∧ G.Adj a b := by
    by_contra h
    push_neg at h
    have hs : neighborsWithin G univ a ⊆ {z} := by
      intro x hx
      by_contra hn
      exact h x (fun e => hn (mem_singleton.mpr e)) (mem_neighborsWithin.mp hx).2
    have hle := card_le_card hs
    rw [card_singleton] at hle
    change degree G a ≤ 1 at hle
    omega
  let X := neighborsWithin G univ a
  let Y := neighborsWithin G univ b
  have hx : X.card = 5 := hda
  have hy : Y.card = 5 := hR b hbz
  have hdj : Disjoint X Y := disjoint_neighborhoods ht hab
  have hun : X ∪ Y = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, hn, card_union_of_disjoint hdj, hx, hy]
  have compl (X Y : Finset V) (hdj : Disjoint X Y) (hu : X ∪ Y = univ) : Xᶜ = Y := by
    ext x
    have hx : x ∈ X ∨ x ∈ Y := mem_union.mp (hu ▸ mem_univ x)
    simp only [mem_compl]
    exact ⟨fun h => hx.resolve_left h, fun h h' => disjoint_left.mp hdj h' h⟩
  have hX := compl X Y hdj hun
  have hY := compl Y X hdj.symm (by rwa [union_comm])
  have sums : (∑ x ∈ X, degree G x) = (∑ y ∈ Y, degree G y) := by
    have fx (x : V) (hx : x ∈ X) : degree G x = (neighborsWithin G Y x).card :=
      (degree_outside_independent (fun i hi j hj => independent_neighborhood ht hi hj) hx).trans
        (congrArg (fun S => (neighborsWithin G S x).card) hX)
    have fy (y : V) (hy : y ∈ Y) : degree G y = (neighborsWithin G X y).card :=
      (degree_outside_independent (fun i hi j hj => independent_neighborhood ht hi hj) hy).trans
        (congrArg (fun S => (neighborsWithin G S y).card) hY)
    exact (sum_congr rfl fx).trans ((count_across_comm G X Y).trans (sum_congr rfl fy).symm)
  have htot := sum_union (f := degree G) hdj
  rw [hun, hs] at htot
  have not_in (S : Finset V) (hSz : z ∉ S) (hSc : S.card = 5) : ∑ x ∈ S, degree G x = 25 := by
    rw [sum_const_nat (m := 5) (fun x hx => hR x (fun he => hSz (he ▸ hx))), hSc]
  by_cases hzX : z ∈ X
  · have hh := not_in Y (disjoint_left.mp hdj hzX) hy
    omega
  · have hh := not_in X hzX hx
    omega

/-- The precise edge-count bound used by Lemma 5.5 at orders 9 and 10. -/
theorem small_order_leave_bound (A : PSTS V) (hA : A.Maximal)
    (hn : Fintype.card V = 9 ∨ Fintype.card V = 10)
    (hd : ∀ x, degree A.leave x ≤ Fintype.card V - 5) :
    edgeCount A.leave ≤ Fintype.card V * (Fintype.card V - 5) / 2 - 2 := by
  classical
  have ht ⦃x y z : V⦄ (hxy : A.leave.Adj x y) (hyz : A.leave.Adj y z) (hzx : A.leave.Adj z x) : False :=
    ((PSTS.maximal_iff_no_triangle A).mp hA) ⟨x, y, z, hxy, hyz, hzx⟩
  have hh := A.leave_edge_add
  have hsum := sum_degree A.leave
  rcases hn with hn | hn
  · have h9 : (9 : ℕ).choose 2 = 36 := by decide
    rw [hn, h9] at hh
    rw [hn]
    change edgeCount A.leave ≤ 16
    have hu (x : V) : degree A.leave x ≤ 4 := by simpa [hn] using hd x
    have hle := sum_le_sum (s := univ) (g := fun _ => 4) (fun x _ => hu x)
    simp only [hn, hsum, sum_const, nsmul_eq_mul, card_univ, Nat.cast_id] at hle
    by_contra hb
    have he : edgeCount A.leave = 18 := by omega
    have hreg (x : V) : degree A.leave x = 4 := by
      have hs := add_sum_erase univ (degree A.leave) (mem_univ x)
      rw [hsum, he] at hs
      have hh := sum_le_sum (s := univ.erase x) (g := fun _ => 4) (fun x _ => hu x)
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem (mem_univ x),
        card_univ, hn] at hh
      have := hu x
      omega
    exact not_four_regular_nine A.leave hn ht hreg
  · have h10 : (10 : ℕ).choose 2 = 45 := by decide
    rw [hn, h10] at hh
    rw [hn]
    change edgeCount A.leave ≤ 23
    have hu (x : V) : degree A.leave x ≤ 5 ∧ degree A.leave x % 2 = 1 :=
      ⟨by simpa [hn] using hd x, by simpa [hn] using A.leave_degree_parity x⟩
    have hle := sum_le_sum (s := univ) (g := fun _ => 5) (fun x _ => (hu x).1)
    simp only [hn, hsum, sum_const, nsmul_eq_mul, card_univ, Nat.cast_id] at hle
    by_contra hb
    have he : edgeCount A.leave = 24 := by omega
    exact not_odd_subfive_ten A.leave hn ht hu he

/-- The leave bound used at the start of Lemma 5.5, including both small orders. -/
theorem maximal_large_leave_upper (A : PSTS V) (hA : A.Maximal)
    (hu : 9 ≤ Fintype.card V) (hm : Fintype.card V % 3 ≠ 2)
    (hd : ∀ x, degree A.leave x ≤ Fintype.card V - 5) :
    edgeCount A.leave ≤ Fintype.card V * (Fintype.card V - 5) / 2 - 2 := by
  classical
  by_cases hsmall : Fintype.card V = 9 ∨ Fintype.card V = 10
  · exact small_order_leave_bound A hA hsmall hd
  let u := Fintype.card V
  have hu' : 12 ≤ u := by dsimp [u]; omega
  have ht : A.leave.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hs.2
    exact ((PSTS.maximal_iff_no_triangle A).mp hA) ⟨a, b, c,
      hs.1 (by simp) (by simp) hab, hs.1 (by simp) (by simp) hbc,
      hs.1 (by simp) (by simp) hac.symm⟩
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) ht
  rw [SimpleGraph.turanNumber_two, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, ← edgeCount_eq_natCard] at h
  have hi : u ^ 2 + 8 ≤ 2 * (u * (u - 5)) := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu'
    rw [hv, show 12 + v - 5 = 7 + v by omega]
    nlinarith
  change edgeCount A.leave ≤ u ^ 2 / 4 at h
  change edgeCount A.leave ≤ u * (u - 5) / 2 - 2
  omega

end SmallOrders

section Completion

open BryantHorsley.Graph AHM
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem complete_colours (B : PSTS V) [DecidableRel B.leave.Adj]
    (κ : B.leave.lineGraph.Coloring (Fin 3)) :
    ∃ C : PSTS (V ⊕ Fin 3),
      (∀ t ∈ B.blocks, t.map Function.Embedding.inl ∈ C.blocks) ∧
      (∀ x y, C.leave.Adj x y → (x.isLeft ↔ ¬ y.isLeft)) ∧
      ∀ x : V, degree C.leave (Sum.inl x) + degree B.leave x = 3 := by
  classical
  let f : V ↪ V ⊕ Fin 3 := Function.Embedding.inl
  let g : Fin 3 ↪ V ⊕ Fin 3 := Function.Embedding.inr
  let U := Ucol V 3
  let M := mapPSTS B f
  let P := C0 B.leave κ
  have hdis (x y) (hne : x ≠ y) (hM : M.Covered x y) (hP : P.Covered x y) : False := by
    obtain ⟨a, b, rfl, rfl, hc⟩ := covered_map_range (B := B) (f := f) hM
    have hab : a ≠ b := fun e => hne (congrArg f e)
    exact ((C0_cov_inl B.leave κ hab).mp hP).2 hc
  let D := unionPSTS M P hdis
  let F : PSTS (Fin 3) := {
    blocks := {univ}
    triple := by intro t h; rw [mem_singleton.mp h, card_univ, Fintype.card_fin]
    pair_unique := by intro t s x y ht hs _ _ _ _ _; rw [mem_singleton.mp ht, mem_singleton.mp hs] }
  let Q := mapPSTS F g
  have hdis' (x y) (hne : x ≠ y) (hD : D.Covered x y) (hQ : Q.Covered x y) : False := by
    obtain ⟨a, b, rfl, rfl, _⟩ := covered_map_range (B := F) (f := g) hQ
    rcases covered_unionPSTS.mp hD with hm | hp
    · obtain ⟨x, y, he, _, _⟩ := covered_map_range (B := B) (f := f) hm
      have he' : (Sum.inr a : V ⊕ Fin 3) = Sum.inl x := he
      contradiction
    · exact C_not_cov_inr (Repacking.refl U P) (fun e => hne (congrArg g e)) hp
  let C := unionPSTS D Q hdis'
  have old (x y : V) : ¬ C.leave.Adj (Sum.inl x) (Sum.inl y) := by
    rintro ⟨hn, hcov⟩
    have hxy : x ≠ y := fun e => hn (congrArg f e)
    apply hcov
    apply covered_unionPSTS.mpr ∘ Or.inl ∘ covered_unionPSTS.mpr
    by_cases h : B.Covered x y
    · exact Or.inl (covered_mapPSTS_iff.mpr h)
    · exact Or.inr ((C0_cov_inl B.leave κ hxy).mpr ⟨hxy, h⟩)
  have new (c d : Fin 3) : ¬ C.leave.Adj (Sum.inr c) (Sum.inr d) := by
    rintro ⟨_, hn⟩
    apply hn
    exact covered_unionPSTS.mpr (Or.inr (covered_mapPSTS_iff.mpr
      ⟨univ, mem_singleton_self _, mem_univ _, mem_univ _⟩))
  refine ⟨C, ?_, ?_, ?_⟩
  · intro t ht
    exact mem_union_left _ (mem_union_left _ (mem_mapPSTS.mpr ⟨t, ht, rfl⟩))
  · intro x y h
    cases x <;> cases y
    · exact (old _ _ h).elim
    · simp
    · simp
    · exact (new _ _ h).elim
  · intro x
    let N := neighborsWithin B.leave univ x
    let col (y : {y // y ∈ N}) : Fin 3 :=
      κ ⟨s(x, y.val), B.leave.mem_edgeSet.mpr (mem_neighborsWithin.mp y.property).2⟩
    have inj : Function.Injective col := by
      intro y z he
      by_contra hn
      have hyz : y.val ≠ z.val := fun eq => hn (Subtype.ext eq)
      have hel : s(x, y.val) ≠ s(x, z.val) := by
        intro hh
        rcases Sym2.eq_iff.mp hh with h | h
        · exact hyz h.2
        · exact (mem_neighborsWithin.mp z.property).2.ne h.1
      exact κ.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun e => hel (congrArg Subtype.val e), x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) he
    let K := N.attach.image col
    have hK : K.card = degree B.leave x := by
      rw [card_image_of_injective _ inj, card_attach]
      rfl
    have hcov (c : Fin 3) : C.Covered (f x) (g c) ↔ c ∈ K := by
      have notM : ¬ M.Covered (f x) (g c) := by
        intro h
        obtain ⟨_, a, _, he, _⟩ := covered_map_range (B := B) (f := f) h
        have hbad : (Sum.inr c : V ⊕ Fin 3) = Sum.inl a := he
        contradiction
      have notQ : ¬ Q.Covered (f x) (g c) := by
        intro h
        obtain ⟨a, _, he, _, _⟩ := covered_map_range (B := F) (f := g) h
        have hbad : (Sum.inl x : V ⊕ Fin 3) = Sum.inr a := he
        contradiction
      rw [covered_unionPSTS, covered_unionPSTS, or_iff_left notQ, or_iff_right notM]
      constructor
      · rintro ⟨t, ht, hx, hc⟩
        change t ∈ univ.image (cblk B.leave κ) at ht
        obtain ⟨e, _, rfl⟩ := mem_image.mp ht
        have hx' := (mem_cblk_inl B.leave κ).mp hx
        have hc' := (mem_cblk_inr B.leave κ).mp hc
        obtain ⟨y, hey⟩ := Sym2.mem_iff_exists.mp hx'
        have hadj : B.leave.Adj x y := B.leave.mem_edgeSet.mp (hey ▸ e.property)
        let v : {y // y ∈ N} := ⟨y, mem_neighborsWithin.mpr ⟨mem_univ _, hadj⟩⟩
        refine mem_image.mpr ⟨v, mem_attach _ _, ?_⟩
        exact (congrArg κ (Subtype.ext hey)).symm.trans hc'.symm
      · intro hc
        obtain ⟨y, _, rfl⟩ := mem_image.mp hc
        let e : B.leave.edgeSet := ⟨s(x, y.val), B.leave.mem_edgeSet.mpr
          (mem_neighborsWithin.mp y.property).2⟩
        exact ⟨cblk B.leave κ e, mem_image.mpr ⟨e, mem_univ _, rfl⟩,
          (mem_cblk_inl B.leave κ).mpr (Sym2.mem_mk_left _ _), (mem_cblk_inr B.leave κ).mpr rfl⟩
    have hN : neighborsWithin C.leave univ (f x) = Kᶜ.map g := by
      ext y
      cases y with
      | inl y =>
        have H : C.leave.Adj (f x) (Sum.inl y) ↔ False := iff_false_intro (old x y)
        simp only [mem_neighborsWithin, mem_univ, true_and, H, mem_map]
        simp [g]
      | inr c =>
        simp only [mem_neighborsWithin, mem_univ, true_and, mem_map]
        have h : C.leave.Adj (f x) (g c) ↔ c ∉ K := by
          exact and_iff_right_of_imp (fun _ => Sum.inl_ne_inr) |>.trans (not_congr (hcov c))
        change C.leave.Adj (f x) (g c) ↔ _
        simpa [g] using h
    change (neighborsWithin C.leave univ (f x)).card + degree B.leave x = 3
    rw [hN, card_map, ← hK]
    rw [Nat.add_comm]
    simpa using card_add_card_compl K

private theorem eq_two_of_balanced_mean {S : Finset V} {d : V → ℕ}
    (hp : ∀ x ∈ S, d x % 2 = 0) (hb : ∀ x ∈ S, ∀ y ∈ S, d x ≤ d y + 2)
    (hs : ∑ x ∈ S, d x = 2 * S.card) : ∀ x ∈ S, d x = 2 := by
  intro x hx
  have hsum := (add_sum_erase S d hx).trans hs
  have hc := card_erase_add_one hx
  have hp' := hp x hx
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  · have hi (y : V) (hy : y ∈ S.erase x) : d y ≤ 2 := by
      have hu := hb y (mem_of_mem_erase hy) x hx
      omega
    have he := sum_le_sum hi
    simp only [sum_const, smul_eq_mul, Nat.cast_id] at he
    omega
  · have hi (y : V) (hy : y ∈ S.erase x) : 2 ≤ d y := by
      have hu := hb x hx y (mem_of_mem_erase hy)
      omega
    have he := sum_le_sum hi
    simp only [sum_const, smul_eq_mul, Nat.cast_id] at he
    omega

private theorem induced_empty_of_zero (G : SimpleGraph V) (U : Finset V)
    (h : edgeCount (induced G U) = 0) : induced G U = ⊥ := by
  classical
  have he : (induced G U).edgeFinset.card = 0 := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, ← edgeCount_eq_natCard, h]
  ext x y
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hxy
  have hm := (induced G U).mem_edgeFinset.mpr ((induced G U).mem_edgeSet.mpr hxy)
  rw [card_eq_zero.mp he] at hm
  exact notMem_empty _ hm

/-- The final completion in Lemma 5.5, from its prepared leave of order `2u−4`.
    The last two points are supplied by the bipartite completion lemma. -/
theorem complete_from_cubic_stage (U : Finset V) (B : PSTS V)
    (hu : 7 ≤ U.card) (hw : (Uᶜ : Finset V).card + 4 = U.card)
    (hU : induced B.leave U = ⊥)
    (hx : edgeCount (cross B.leave U) = U.card + 2)
    (hW : edgeCount (induced B.leave Uᶜ) = U.card - 7) :
    ∃ D : PSTS (Fin (2 * U.card + 1)), D.Complete ∧
      ∃ e : V ↪ Fin (2 * U.card + 1), ∀ t ⊆ U, t ∈ B.blocks → t.map e ∈ D.blocks := by
  classical
  obtain ⟨C, hr, hC3, hcol, _⟩ := lemma_5_4 U B hu hw hU hx hW
  obtain ⟨κ⟩ := hcol
  obtain ⟨T, hT, hTb, hTd⟩ := complete_colours C κ
  let f : V ↪ V ⊕ Fin 3 := Function.Embedding.inl
  let S := U.map f
  let W := Sᶜ
  have hS : S.card = U.card := card_map f
  have hmem (x : V) : f x ∈ S ↔ x ∈ U := mem_map' f
  have honly (y : V ⊕ Fin 3) (hy : y ∈ S) : ∃ x, x ∈ U ∧ y = f x := by
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
    exact ⟨a, ha, rfl⟩
  have hn : Fintype.card (V ⊕ Fin 3) = 2 * U.card - 1 := by
    have he := card_add_card_compl U
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hWc : W.card + 1 = U.card := by
    have he := card_add_card_compl S
    change S.card + W.card = _ at he
    omega
  have hTb' (x y : V ⊕ Fin 3) (h : T.leave.Adj x y) : x ∈ S ↔ y ∉ S := by
    have H (a : V) (b : Fin 3) (h : T.leave.Adj (f a) (Sum.inr b)) : f a ∈ S := by
      apply (hmem a).mpr
      by_contra hn
      have hz : degree T.leave (f a) = 0 := by
        have hh : degree T.leave (f a) + degree C.leave a = 3 := hTd a
        rw [hC3 a hn] at hh
        omega
      have hh : 0 < degree T.leave (f a) := card_pos.mpr
        ⟨_, mem_neighborsWithin.mpr ⟨mem_univ _, h⟩⟩
      omega
    have hR (b : Fin 3) : (Sum.inr b : V ⊕ Fin 3) ∉ S := by
      intro hm
      obtain ⟨a, ha, he⟩ := honly _ hm
      have hbad : (Sum.inr b : V ⊕ Fin 3) = Sum.inl a := he
      contradiction
    have hbest := hTb x y h
    cases x <;> cases y
    · simp at hbest
    · exact ⟨fun _ => hR _, fun _ => H _ _ h⟩
    · exact ⟨fun hr => (hR _ hr).elim, fun hh => (hh (H _ _ h.symm)).elim⟩
    · simp at hbest
  have Tcross : cross T.leave S = T.leave := by
    ext x y
    exact ⟨And.left, fun h => ⟨h, hTb' x y h⟩⟩
  have Tinside : induced T.leave S = ⊥ := by
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro h
    exact ((hTb' x.val y.val h).mp x.property) y.property
  have Toutside : induced T.leave W = ⊥ := by
    ext x y
    simp only [SimpleGraph.bot_adj, iff_false]
    intro h
    exact (mem_compl.mp x.property) ((hTb' x.val y.val h).mpr (mem_compl.mp y.property))
  have TCdegrees (x : V) : degree T.leave (f x) + degree C.leave x = 3 := hTd x
  have hCs : ∑ x ∈ U, degree C.leave x = U.card + 2 := by
    have hh := sum_degrees_on C.leave U
    have ⟨_, _, hxc⟩ := hr.edge_counts
    have hz : edgeCount (⊥ : SimpleGraph {x // x ∈ U}) = 0 := by rw [edgeCount_eq_natCard]; simp
    rw [hr.induced_leave, hU, hz, hxc, hx, mul_zero, zero_add] at hh
    exact hh
  have hTs : ∑ x ∈ S, degree T.leave x = 2 * W.card := by
    rw [show S = U.map f from rfl, sum_map]
    have hh := sum_congr (s₁ := U) rfl (fun x _ => TCdegrees x)
    simp only [sum_add_distrib, hCs, sum_const, nsmul_eq_mul, Nat.cast_id] at hh
    omega
  obtain ⟨R, hr', hb⟩ := PSTS.exists_balanced_repacking S T
  have Rinside : induced R.leave S = ⊥ := hr'.induced_leave.trans Tinside
  have Routside : induced R.leave W = ⊥ := by
    apply induced_empty_of_zero
    have h := repacking_compl_count hr'
    change edgeCount (induced R.leave W) = edgeCount (induced T.leave W) at h
    rw [h, Toutside, edgeCount_eq_natCard]
    simp
  have hRdeg (x : V ⊕ Fin 3) (hx : x ∈ S) : degree R.leave x ≤ 2 := by
    obtain ⟨a, ha, rfl⟩ := honly _ hx
    have hop := C.leave_degree_parity a
    have hCcard : Fintype.card V = 2 * U.card - 4 := by
      have he := card_add_card_compl U
      omega
    have ht := TCdegrees a
    rw [hr'.degree_inside hx]
    omega
  have hRwdeg : ∀ x ∈ W, degree R.leave x = 2 := by
    apply eq_two_of_balanced_mean
    · intro x hx
      have hh := R.leave_degree_parity x
      omega
    · exact fun x hx y hy => hb (mem_compl.mp hx) (mem_compl.mp hy)
    · have hh := sum_degrees_on R.leave W
      have hxc : cross R.leave W = cross R.leave S := cross_compl R.leave S
      have ⟨_, _, hx'⟩ := hr'.edge_counts
      have hzero : edgeCount (⊥ : SimpleGraph {x // x ∈ W}) = 0 := by rw [edgeCount_eq_natCard]; simp
      rw [Routside, hzero, hxc, hx', cross_count, Tcross, hTs, mul_zero, zero_add] at hh
      exact hh
  have hRb (x y) (h : R.leave.Adj x y) : (x ∈ S ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ S) := by
    by_cases hx : x ∈ S
    · left
      refine ⟨hx, mem_compl.mpr (fun hy => ?_)⟩
      have hh : (induced R.leave S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := h
      rw [Rinside] at hh
      exact hh
    · right
      refine ⟨mem_compl.mpr hx, ?_⟩
      by_contra hy
      have hh : (induced R.leave W).Adj ⟨x, mem_compl.mpr hx⟩ ⟨y, mem_compl.mpr hy⟩ := h
      rw [Routside] at hh
      exact hh
  obtain ⟨D, hD, ⟨e⟩⟩ := L610.lemma_6_10 R S W disjoint_compl_right
    (fun x => by
      by_cases hx : x ∈ S
      · exact Or.inl hx
      · exact Or.inr (mem_compl.mpr hx))
    (by omega) hRb (fun x hx => by rw [hRwdeg x hx]; omega)
    (fun x hx => (hRdeg x hx).trans (by omega))
  have hc : Fin (2 * S.card + 1) ≃ Fin (2 * U.card + 1) := finCongr (by rw [hS])
  refine ⟨mapPSTS D hc.toEmbedding, ?_, f.trans (e.points.trans hc.toEmbedding), ?_⟩
  · intro x y hxy
    have he : hc.symm x ≠ hc.symm y := hc.symm.injective.ne hxy
    have hh := covered_mapPSTS_iff (B := D) (f := hc.toEmbedding) (x := hc.symm x) (y := hc.symm y)
    simpa using hh.mpr (hD he)
  · intro t ht htB
    have hCt := hr.blocks_inside ht |>.mpr htB
    have hTt := hT t hCt
    have hsub : t.map f ⊆ S := map_subset_map.mpr ht
    have hRt := hr'.blocks_inside hsub |>.mpr hTt
    have hDt := e.block_mem hRt
    have hh : ((t.map f).map e.points).map hc.toEmbedding ∈ (mapPSTS D hc.toEmbedding).blocks :=
      mem_mapPSTS.mpr ⟨_, hDt, rfl⟩
    simpa [map_map, Function.Embedding.trans_assoc] using hh

private theorem component_degree {X : Type*} [Fintype X] (G : SimpleGraph X)
    (c : G.ConnectedComponent) [Fintype c] (x : c) :
    degree c.toSimpleGraph x = degree G x.val := by
  classical
  let f : c ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  unfold degree
  rw [← Finset.card_map f]
  congr 1
  ext y
  simp only [mem_map, mem_neighborsWithin, mem_univ, true_and]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨⟨y, c.mem_supp_of_adj_mem_supp x.property hy⟩, hy, rfl⟩

private theorem exists_branching_cycle_component {X : Type*} [Fintype X] (G : SimpleGraph X)
    (he : Fintype.card X ≤ edgeCount G) (hn : ¬ ∀ x, degree G x = 2) :
    ∃ c : G.ConnectedComponent, ¬ c.toSimpleGraph.IsAcyclic ∧
      ¬ ∀ x : c, degree G x.val = 2 := by
  classical
  let e : (Σ c : G.ConnectedComponent, c) ≃ X := Equiv.sigmaFiberEquiv G.connectedComponentMk
  have hs : (∑ c : G.ConnectedComponent, ∑ x : c, degree G x.val) = 2 * edgeCount G := by
    rw [← sum_degree]
    calc
      _ = ∑ z : Σ c : G.ConnectedComponent, c, degree G z.2.val := (Fintype.sum_sigma _).symm
      _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hc : (∑ c : G.ConnectedComponent, Fintype.card c) = Fintype.card X := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr e
  by_contra! hall
  -- Every tree contributes a strict deficit; cycle components contribute zero.
  have strict (c : G.ConnectedComponent) (ha : c.toSimpleGraph.IsAcyclic) :
      (∑ x : c, degree G x.val) < 2 * Fintype.card c := by
    have htree : c.toSimpleGraph.IsTree := ⟨c.connected_toSimpleGraph, ha⟩
    have hcnt := htree.card_edgeFinset
    simp_rw [← component_degree G c]
    rw [sum_degree, edgeCount]
    omega
  have bound (c : G.ConnectedComponent) : (∑ x : c, degree G x.val) ≤ 2 * Fintype.card c := by
    by_cases ha : c.toSimpleGraph.IsAcyclic
    · exact (strict c ha).le
    · simp [hall c ha, mul_comm]
  obtain ⟨x, hx⟩ := not_forall.mp hn
  let c := G.connectedComponentMk x
  have ha : c.toSimpleGraph.IsAcyclic := by
    by_contra h
    exact hx (hall c h ⟨x, rfl⟩)
  have hh := Finset.sum_lt_sum (fun c _ => bound c) ⟨c, mem_univ c, strict c ha⟩
  rw [hs, ← Finset.mul_sum, hc] at hh
  omega

private theorem insert_all_new (U : Finset V) (B : PSTS V)
    (hu : induced B.leave U = ⊥)
    (he : Uᶜ.card ≤ edgeCount (induced B.leave Uᶜ))
    (hn : ¬ ∀ x, degree (induced B.leave Uᶜ) x = 2) :
    ∃ D : PSTS V, (∀ t ⊆ U, t ∈ B.blocks → t ∈ D.blocks) ∧
      induced D.leave U = ⊥ ∧ edgeCount (cross D.leave U) = edgeCount (cross B.leave U) ∧
      edgeCount (induced D.leave Uᶜ) + 3 = edgeCount (induced B.leave Uᶜ) ∧
      (D.blocksOfType U 1).card = (B.blocksOfType U 1).card := by
  classical
  let G := induced B.leave Uᶜ
  obtain ⟨c, ha, hd⟩ := exists_branching_cycle_component G (by rwa [Fintype.card_coe]) hn
  let S := c.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS (x : V) (hx : x ∈ S) : x ∉ U := by
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact mem_compl.mp y.property
  let f : c.toSimpleGraph →g B.leave := ⟨fun x => x.val.val, fun h => h⟩
  have hdeg : ¬ ∀ x, degree c.toSimpleGraph x = 2 := by
    intro h
    exact hd (fun x => (component_degree G c x).symm.trans (h x))
  obtain ⟨C, D, t, hr, hD, ht, hts, _⟩ := lemma_4_1 U S B c.toSimpleGraph f
    (fun _ _ e => Subtype.ext (Subtype.ext e))
    (fun x => mem_map.mpr ⟨x.val, Set.mem_toFinset.mpr x.property, rfl⟩) hS
    c.connected_toSimpleGraph ha hdeg
  have htype : PSTS.blockType U t = 0 := by
    unfold PSTS.blockType
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr
      (by intro x hx; simp only [mem_inter] at hx; exact hS x (hts hx.1) hx.2)
  have hC : induced C.leave U = ⊥ := hr.induced_leave.trans hu
  have hD' : induced D.leave U = ⊥ := by
    rw [← hC]
    apply induced_of_used
    intro x hx y _ _
    simp only [PSTS.Covered, PSTS.coveredBy, hD, mem_insert]
    exact ⟨by
      rintro ⟨s, rfl | hs, hxs, hys⟩
      · exact (hS x (hts hxs) hx).elim
      · exact ⟨s, hs, hxs, hys⟩,
      fun ⟨s, hs, hxs, hys⟩ => ⟨s, Or.inr hs, hxs, hys⟩⟩
  have hcross : edgeCount (cross D.leave U) = edgeCount (cross C.leave U) := by
    have h₁ := cross_incidence U C hC
    have h₂ := cross_incidence U D hD'
    rw [hD, sum_insert ht, htype, zero_add] at h₂
    omega
  refine ⟨D, fun b hb h => ?_, hD', hcross.trans hr.edge_counts.2.2, ?_, ?_⟩
  · rw [hD]
    exact mem_insert_of_mem ((hr.blocks_inside hb).mpr h)
  · have h₁ := C.leave_edge_add
    have h₂ := D.leave_edge_add
    rw [edge_split _ U, hC] at h₁
    rw [edge_split _ U, hD', hD, card_insert_of_notMem ht] at h₂
    have h₃ := repacking_compl_count hr
    omega
  · rw [← hr.card_block_type 1]
    unfold PSTS.blocksOfType
    simp [hD, filter_insert, htype]

private theorem trim_all_new (U : Finset V) (B : PSTS V) (k : ℕ)
    (hu : induced B.leave U = ⊥) (he : edgeCount (induced B.leave Uᶜ) = Uᶜ.card - 1 + 3 * k) :
    ∃ D : PSTS V, (∀ t ⊆ U, t ∈ B.blocks → t ∈ D.blocks) ∧
      induced D.leave U = ⊥ ∧ edgeCount (cross D.leave U) = edgeCount (cross B.leave U) ∧
      edgeCount (induced D.leave Uᶜ) = Uᶜ.card - 1 ∧
      (D.blocksOfType U 1).card = (B.blocksOfType U 1).card := by
  induction k generalizing B with
  | zero => exact ⟨B, fun _ _ h => h, hu, rfl, by simpa using he, rfl⟩
  | succ k ih =>
    have hn : ¬ ∀ x, degree (induced B.leave Uᶜ) x = 2 := by
      intro h
      have hh := sum_degree (induced B.leave Uᶜ)
      simp only [h, sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe] at hh
      change Uᶜ.card * 2 = _ at hh
      omega
    obtain ⟨C, hBC, hC, hx, hw, ht⟩ := insert_all_new U B hu (by omega) hn
    obtain ⟨D, hCD, hD, hxc, hwc, htc⟩ := ih C hC (by omega)
    exact ⟨D, fun t ht h => hCD t ht (hBC t ht h), hD, hxc.trans hx, hwc, htc.trans ht⟩

private def erase_block (B : PSTS V) (t : Finset V) : PSTS V where
  blocks := B.blocks.erase t
  triple := fun _ h => B.triple (mem_of_mem_erase h)
  pair_unique := fun _ _ _ _ h h' => B.pair_unique (mem_of_mem_erase h) (mem_of_mem_erase h')

private theorem erase_internal_degree (U : Finset V) (B : PSTS V) {t : Finset V}
    (ht : t ∈ B.blocks) (h1 : PSTS.blockType U t = 1) (x : {x // x ∈ Uᶜ}) :
    degree (induced (erase_block B t).leave Uᶜ) x = degree (induced B.leave Uᶜ) x +
      if x.val ∈ t then 1 else 0 := by
  classical
  let G := induced B.leave Uᶜ
  let H := induced (erase_block B t).leave Uᶜ
  have h2 : (t \ U).card = 2 := by
    have hh := card_sdiff_add_card_inter t U
    have h3 := B.triple ht
    unfold PSTS.blockType at h1
    have he : (t ∩ U).card = 1 := by
      convert h1 using 2 <;> ext z <;> simp
    omega
  obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp h2
  have hA : a ∈ t \ U := by simp [hpair]
  have hB : b ∈ t \ U := by simp [hpair]
  let a' : {x // x ∈ Uᶜ} := ⟨a, mem_compl.mpr (mem_sdiff.mp hA).2⟩
  let b' : {x // x ∈ Uᶜ} := ⟨b, mem_compl.mpr (mem_sdiff.mp hB).2⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hp (z : {x // x ∈ Uᶜ}) : z.val ∈ t ↔ z = a' ∨ z = b' := by
    have h : z.val ∈ t ↔ z.val ∈ t \ U := by simp [mem_compl.mp z.property]
    rw [h, hpair]
    simp [a', b', Subtype.ext_iff]
  have hAdj (z y : {x // x ∈ Uᶜ}) : H.Adj z y ↔ G.Adj z y ∨
      (z = a' ∧ y = b') ∨ (z = b' ∧ y = a') := by
    have same (h : B.Covered z.val y.val)
        (hf : ¬ (z.val ∈ t ∧ y.val ∈ t)) : (erase_block B t).Covered z.val y.val := by
      obtain ⟨s, hs, hz, hy⟩ := h
      exact ⟨s, mem_erase.mpr ⟨fun e => hf ⟨e ▸ hz, e ▸ hy⟩, hs⟩, hz, hy⟩
    have restored (hn : z.val ≠ y.val) (hz : z.val ∈ t) (hy : y.val ∈ t) : H.Adj z y := by
      refine ⟨hn, ?_⟩
      rintro ⟨s, hs, hzs, hys⟩
      exact (mem_erase.mp hs).1 (B.pair_unique (mem_of_mem_erase hs) ht hn hzs hys hz hy)
    constructor
    · intro h
      by_cases hc : B.Covered z.val y.val
      · have hf : z.val ∈ t ∧ y.val ∈ t := by
          by_contra hf
          exact h.2 (same hc hf)
        have hne : z ≠ y := fun e => h.1 (congrArg Subtype.val e)
        rcases (hp z).mp hf.1 with rfl | rfl <;> rcases (hp y).mp hf.2 with rfl | rfl <;> tauto
      · exact Or.inl ⟨h.1, hc⟩
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨h.1, fun ⟨s, hs, hz, hy⟩ => h.2 ⟨s, mem_of_mem_erase hs, hz, hy⟩⟩
      · exact restored hab (mem_sdiff.mp hA).1 (mem_sdiff.mp hB).1
      · exact restored hab.symm (mem_sdiff.mp hB).1 (mem_sdiff.mp hA).1
  have hnot : ¬ G.Adj a' b' := fun h => h.2 ⟨t, ht, (mem_sdiff.mp hA).1, (mem_sdiff.mp hB).1⟩
  change degree H x = degree G x + if x.val ∈ t then 1 else 0
  simp only [hp, degree]
  by_cases ha : x = a'
  · subst x
    have he : neighborsWithin H univ a' = insert b' (neighborsWithin G univ a') := by
      ext z
      simp [mem_neighborsWithin, hAdj, hab', or_comm]
    rw [he, card_insert_of_notMem (by simpa using hnot)]
    simp
  by_cases hb : x = b'
  · subst x
    have he : neighborsWithin H univ b' = insert a' (neighborsWithin G univ b') := by
      ext z
      simp [mem_neighborsWithin, hAdj, hab'.symm, or_comm]
    rw [he, card_insert_of_notMem (by simpa [G.adj_comm b' a'] using hnot)]
    simp
  · have he : neighborsWithin H univ x = neighborsWithin G univ x := by
      ext z
      simp [mem_neighborsWithin, hAdj, ha, hb]
    rw [he]
    simp [ha, hb]

private theorem erase_one_not_regular (U : Finset V) (B : PSTS V)
    (htwo : 2 ≤ (B.blocksOfType U 1).card) :
    ∃ t ∈ B.blocksOfType U 1, ¬ ∀ x, degree (induced (erase_block B t).leave Uᶜ) x = 2 := by
  classical
  obtain ⟨s, hs, t, ht, hne⟩ := Finset.one_lt_card.mp (show 1 < (B.blocksOfType U 1).card by omega)
  by_contra! h
  have hs' := PSTS.mem_blocksOfType.mp hs
  have ht' := PSTS.mem_blocksOfType.mp ht
  -- If both erasures give degree two, the deficits identify the same new pair.
  have hsame (x : V) (hx : x ∉ U) : x ∈ s ↔ x ∈ t := by
    let y : {x // x ∈ Uᶜ} := ⟨x, mem_compl.mpr hx⟩
    have hds := (erase_internal_degree U B hs'.1 hs'.2 y).symm.trans (h s hs y)
    have hdt := (erase_internal_degree U B ht'.1 ht'.2 y).symm.trans (h t ht y)
    change _ + (if x ∈ s then 1 else 0) = 2 at hds
    change _ + (if x ∈ t then 1 else 0) = 2 at hdt
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt] at * <;> omega
  have h2 : 1 < (s \ U).card := by
    have hh := card_sdiff_add_card_inter s U
    have h3 := B.triple hs'.1
    have he : (s ∩ U).card = 1 := by
      unfold PSTS.blockType at hs'
      convert hs'.2 using 2 <;> ext z <;> simp
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  obtain ⟨has, haU⟩ := mem_sdiff.mp ha
  obtain ⟨hbs, hbU⟩ := mem_sdiff.mp hb
  exact hne (B.pair_unique hs'.1 ht'.1 hab has hbs ((hsame a haU).mp has) ((hsame b hbU).mp hbs))

private theorem prepare_large (U : Finset V) (B : PSTS V) (k : ℕ)
    (hw : 3 ≤ Uᶜ.card) (hu : induced B.leave U = ⊥)
    (he : edgeCount (induced B.leave Uᶜ) = Uᶜ.card - 1 + 3 * k)
    (htwo : 2 ≤ (B.blocksOfType U 1).card) :
    ∃ D : PSTS V, (∀ t ⊆ U, t ∈ B.blocks → t ∈ D.blocks) ∧
      induced D.leave U = ⊥ ∧ edgeCount (cross D.leave U) = edgeCount (cross B.leave U) + 2 ∧
      edgeCount (induced D.leave Uᶜ) = Uᶜ.card - 3 := by
  classical
  obtain ⟨C, hBC, hC, hCx, hCw, hCt⟩ := trim_all_new U B k hu he
  obtain ⟨t, ht, hn⟩ := erase_one_not_regular U C (by rwa [hCt])
  obtain ⟨ht, ht1⟩ := PSTS.mem_blocksOfType.mp ht
  let E := erase_block C t
  have hE : C.blocks = insert t E.blocks := (insert_erase ht).symm
  have hEU : induced E.leave U = ⊥ := (induced_insert_type_one hE ht1).symm.trans hC
  obtain ⟨_, hx, he⟩ := insert_type_one hE (notMem_erase t _) ht1 hEU
  obtain ⟨D, hED, hD, hDx, hDw, _⟩ := insert_all_new U E hEU (by omega) hn
  refine ⟨D, fun b hb hbB => hED b hb ?_, hD, by omega, by omega⟩
  have hbC := hBC b hb hbB
  refine mem_erase.mpr ⟨fun e => ?_, hbC⟩
  have h := (PSTS.type_three (U := U) hbC).mpr hb
  rw [e, ht1] at h
  omega

private theorem complete_original {X : Type*} [Fintype X] (A : PSTS X)
    (B : PSTS V) (U : Finset V) (f : X ↪ V) (hUc : U.card = Fintype.card X)
    (hu : 9 ≤ U.card) (hw : Uᶜ.card = U.card - 4)
    (hB : induced B.leave U = ⊥) (hx : edgeCount (cross B.leave U) = U.card + 2)
    (he : edgeCount (induced B.leave Uᶜ) = U.card - 7)
    (hf : ∀ x, f x ∈ U) (hAB : ∀ b ∈ A.blocks, b.map f ∈ B.blocks) :
    ∃ D : PSTS (Fin (2 * Fintype.card X + 1)), D.Complete ∧ Nonempty (A.Embedding D) := by
  classical
  obtain ⟨D, hD, e, heD⟩ := complete_from_cubic_stage U B (by omega) (by omega) hB hx he
  have hcongr : Fin (2 * U.card + 1) ≃ Fin (2 * Fintype.card X + 1) := finCongr (by rw [hUc])
  refine ⟨mapPSTS D hcongr.toEmbedding, ?_, ⟨⟨f.trans (e.trans hcongr.toEmbedding), ?_⟩⟩⟩
  · intro x y hxy
    have he : hcongr.symm x ≠ hcongr.symm y := hcongr.symm.injective.ne hxy
    have hh := covered_mapPSTS_iff (B := D) (f := hcongr.toEmbedding)
      (x := hcongr.symm x) (y := hcongr.symm y)
    simpa using hh.mpr (hD he)
  · intro b hb
    have hsub : b.map f ⊆ U := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact hf y
    have hbm := heD _ hsub (hAB b hb)
    have hh : ((b.map f).map e).map hcongr.toEmbedding ∈ (mapPSTS D hcongr.toEmbedding).blocks :=
      mem_mapPSTS.mpr ⟨_, hbm, rfl⟩
    simpa [map_map, Function.Embedding.trans_assoc] using hh

/-- The minimum-edge branch of Lemma 5.5. No all-new insertion is needed. -/
theorem lemma_5_5_at_threshold (A : PSTS V) (hA : A.Maximal)
    (hu : 9 ≤ Fintype.card V) (hm : Fintype.card V % 3 ≠ 2)
    (hd : ∀ x, degree A.leave x ≤ Fintype.card V - 5)
    (he : edgeCount A.leave = 3 * Fintype.card V - 18) :
    ∃ D : PSTS (Fin (2 * Fintype.card V + 1)), D.Complete ∧ Nonempty (A.Embedding D) := by
  classical
  let u := Fintype.card V
  let w := u - 4
  let U := Ucol V w
  let f : V ↪ V ⊕ Fin w := Function.Embedding.inl
  obtain ⟨C, hC, hU, hx, hw, hct⟩ := lemma_5_2 A hu hd he.ge
  change ∀ t ∈ A.blocks, t.map f ∈ C.blocks at hC
  change induced C.leave U = ⊥ at hU
  change edgeCount (cross C.leave U) = u at hx
  change edgeCount (induced C.leave Uᶜ) = edgeCount A.leave + 10 - 2 * u at hw
  change (C.blocksOfType U 1).card = u * (u - 5) / 2 - edgeCount A.leave at hct
  have hup := maximal_large_leave_upper A hA hu hm hd
  change edgeCount A.leave ≤ u * (u - 5) / 2 - 2 at hup
  have hmul : 4 ≤ u * (u - 5) := by
    have h1 : 1 ≤ u := by dsimp [u]; omega
    have h4 : 4 ≤ u - 5 := by dsimp [u]; omega
    simpa using Nat.mul_le_mul h1 h4
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (C.blocksOfType U 1).card by omega)
  obtain ⟨ht, ht1⟩ := PSTS.mem_blocksOfType.mp ht
  let B := erase_block C t
  have hi : C.blocks = insert t B.blocks := (insert_erase ht).symm
  have hB : induced B.leave U = ⊥ := (induced_insert_type_one hi ht1).symm.trans hU
  obtain ⟨_, hxc, hwc⟩ := insert_type_one hi (notMem_erase t _) ht1 hB
  have hUc : U.card = u := by
    have hh : U = univ.map f := by ext z; cases z <;> simp [U, Ucol, f]
    simp [hh, u]
  have hWc : (Uᶜ : Finset (V ⊕ Fin w)).card = w := by
    have hh := card_add_card_compl U
    rw [Fintype.card_sum, Fintype.card_fin, hUc] at hh
    change u + _ = u + w at hh
    omega
  refine complete_original A B U f hUc (by rwa [hUc]) (by rw [hWc, hUc])
    hB (by omega) (by
      rw [hUc]
      change edgeCount A.leave = 3 * u - 18 at he
      change 9 ≤ u at hu
      omega) (fun _ => inl_mem_Ucol) ?_
  intro b hb
  have hsub : b.map f ⊆ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact inl_mem_Ucol
  have hne : b.map f ≠ t := by
    intro eq
    have hthree := (PSTS.type_three (U := U) (hC b hb)).mpr hsub
    rw [eq, ht1] at hthree
    omega
  exact mem_erase.mpr ⟨hne, hC b hb⟩

/-- Lemma 5.5: the large-leave case of the embedding theorem. -/
theorem lemma_5_5 (A : PSTS V) (hA : A.Maximal)
    (hu : 9 ≤ Fintype.card V) (hm : Fintype.card V % 3 ≠ 2)
    (hd : ∀ x, degree A.leave x ≤ Fintype.card V - 5)
    (he : 3 * Fintype.card V - 18 ≤ edgeCount A.leave) :
    ∃ D : PSTS (Fin (2 * Fintype.card V + 1)), D.Complete ∧ Nonempty (A.Embedding D) := by
  classical
  by_cases hmin : edgeCount A.leave = 3 * Fintype.card V - 18
  · exact lemma_5_5_at_threshold A hA hu hm hd hmin
  let u := Fintype.card V
  let w := u - 4
  let U := Ucol V w
  let f : V ↪ V ⊕ Fin w := Function.Embedding.inl
  obtain ⟨B, hAB, hU, hx, hw, ht⟩ := lemma_5_2 A hu hd he
  change ∀ t ∈ A.blocks, t.map f ∈ B.blocks at hAB
  change induced B.leave U = ⊥ at hU
  change edgeCount (cross B.leave U) = u at hx
  change edgeCount (induced B.leave Uᶜ) = edgeCount A.leave + 10 - 2 * u at hw
  change (B.blocksOfType U 1).card = u * (u - 5) / 2 - edgeCount A.leave at ht
  have hUc : U.card = u := by
    have h : U = univ.map f := by ext z; cases z <;> simp [U, Ucol, f]
    simp [h, u]
  have hWc : Uᶜ.card = w := by
    have h := card_add_card_compl U
    rw [Fintype.card_sum, Fintype.card_fin, hUc] at h
    change u + _ = u + w at h
    omega
  have hup := maximal_large_leave_upper A hA hu hm hd
  change edgeCount A.leave ≤ u * (u - 5) / 2 - 2 at hup
  have hmul : 4 ≤ u * (u - 5) := by
    have h1 : 1 ≤ u := by dsimp [u]; omega
    have h4 : 4 ≤ u - 5 := by dsimp [u]; omega
    simpa using Nat.mul_le_mul h1 h4
  have hmod : 3 ∣ edgeCount A.leave := by
    have h := A.leave_edge_add
    change edgeCount A.leave + 3 * A.blocks.card = u.choose 2 at h
    obtain ⟨m, hm'⟩ := choose_two_dvd (show u % 3 = 0 ∨ u % 3 = 1 by dsimp [u]; omega)
    exact ⟨m - A.blocks.card, by omega⟩
  have hk : ∃ k, edgeCount (induced B.leave Uᶜ) = Uᶜ.card - 1 + 3 * k := by
    change 9 ≤ u at hu
    change 3 * u - 18 ≤ edgeCount A.leave at he
    change edgeCount A.leave ≠ 3 * u - 18 at hmin
    refine ⟨(edgeCount A.leave - (3 * u - 15)) / 3, ?_⟩
    dsimp [w] at hWc
    omega
  obtain ⟨k, hk⟩ := hk
  have hw3 : 3 ≤ Uᶜ.card := by rw [hWc]; dsimp [w, u]; omega
  obtain ⟨C, hBC, hC, hxc, hwc⟩ := prepare_large U B k hw3 hU hk (by omega)
  have hf (x : V) : f x ∈ U := inl_mem_Ucol
  exact complete_original A C U f hUc (by rw [hUc]; exact hu)
    (by rw [hWc, hUc]) hC (by omega) (by dsimp [w] at hWc; omega) hf
    (fun t ht => hBC _ (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact hf y) (hAB t ht))

end Completion

#print axioms lemma_5_1
#print axioms lemma_5_2
#print axioms cubic_degrees
#print axioms lemma_5_4
#print axioms small_order_leave_bound
#print axioms maximal_large_leave_upper
#print axioms complete_from_cubic_stage
#print axioms lemma_5_5_at_threshold
#print axioms lemma_5_5

end Sec5
end BryantHorsley
