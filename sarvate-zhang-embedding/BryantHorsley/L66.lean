module

public import BryantHorsley.AHM

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

open Finset Colouring BryantHorsley.Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The multiset invariant used by the switching lemmas implies Definition 3.1. -/
theorem Repacking.of_profile {U : Finset V} {B C : PSTS V}
    (h : profile U C.blocks = profile U B.blocks) : Repacking U B C := by
  refine ⟨card_eq_of_profile h, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact and_congr_right (fun _ => not_congr (used_eq_of_profile h hx hy))
  · intro t ht
    exact mem_iff_of_profile ⟨B, rfl⟩ ⟨C, rfl⟩ h ht
  · intro x hx
    have he : (C.through x).card = (B.through x).card := by
      classical
      unfold PSTS.through
      convert card_filter_mem_eq_of_profile h hx using 2 <;> ext t <;> simp
    have hB := B.leave_degree_add x
    have hC := C.leave_degree_add x
    omega

namespace L66

private theorem degree_eq (B : PSTS V) {U : Finset V} {x : V} (hx : x ∈ U) :
    degree (cross B.leave U) x = (neighborsWithin B.leave Uᶜ x).card := by
  unfold degree
  congr 1
  ext y
  simp [cross, hx, and_comm]

private def withoutPoint (D : PSTS V) (c : V) : PSTS V where
  blocks := D.blocks.filter (fun t => c ∉ t)
  triple := by
    intro t ht
    exact D.triple (mem_filter.mp ht).1
  pair_unique := by
    intro s t x y hs ht
    exact D.pair_unique (mem_filter.mp hs).1 (mem_filter.mp ht).1

omit [Fintype V] in
private theorem profile_omit (D : PSTS V) {U : Finset V} {c : V} (hc : c ∈ U) :
    profile U (withoutPoint D c).blocks = (profile U D.blocks).filter (fun s => c ∉ s) := by
  simp [profile, withoutPoint, Multiset.filter_map, hc]

private def spokes (c : V) (S : Finset V) : Multiset (Finset V) :=
  S.val.map (fun x => {c, x})

omit [Fintype V] in
private theorem omit_eq {B D : PSTS V} {U S : Finset V} {c : V} (hc : c ∈ U)
    (hB : ∀ t ∈ B.blocks, c ∉ t)
    (h : profile U D.blocks = profile U B.blocks + spokes c S) :
    profile U (withoutPoint D c).blocks = profile U B.blocks := by
  rw [profile_omit _ hc, h, Multiset.filter_add, ← profile_omit _ hc]
  have he : (withoutPoint B c).blocks = B.blocks := filter_eq_self.mpr hB
  rw [he]
  simp [spokes, Multiset.filter_map]

omit [Fintype V] in
private theorem dummy_shape {B D : PSTS V} {U S : Finset V} {c : V} (hc : c ∈ U)
    (hS : S ⊆ U.erase c) (hB : ∀ t ∈ B.blocks, c ∉ t)
    (h : profile U D.blocks = profile U B.blocks + spokes c S) {t : Finset V}
    (ht : t ∈ D.blocks) (hct : c ∈ t) :
    ∃ x ∈ S, ∃ w ∉ U, t = {c, x, w} := by
  have hm : t ∩ U ∈ profile U D.blocks := Multiset.mem_map_of_mem _ ht
  rw [h, Multiset.mem_add] at hm
  rcases hm with hm | hm
  · obtain ⟨s, hs, hs'⟩ := Multiset.mem_map.mp hm
    exact (hB s hs (mem_inter.mp (hs'.symm ▸ mem_inter.mpr ⟨hct, hc⟩)).1).elim
  · obtain ⟨x, hx, he⟩ := Multiset.mem_map.mp hm
    have hxU := mem_erase.mp (hS hx)
    have hxt : x ∈ t := (mem_inter.mp (he ▸ mem_insert_of_mem (mem_singleton_self x))).1
    obtain ⟨w, hwc, hwx, htw⟩ := Colouring.exists_third (D.triple ht) hct hxt hxU.1.symm
    have hwU : w ∉ U := by
      intro hw
      have hwi : w ∈ t ∩ U := mem_inter.mpr ⟨by rw [htw]; simp, hw⟩
      rw [← he] at hwi
      simp [hwc, hwx] at hwi
    exact ⟨x, hx, w, hwU, htw⟩

omit [Fintype V] in
private theorem dummy_witness {B D : PSTS V} {U S : Finset V} {c : V}
    (hS : S ⊆ U.erase c)
    (h : profile U D.blocks = profile U B.blocks + spokes c S) {x : V} (hx : x ∈ S) :
    ∃ w ∉ U, ({c, x, w} : Finset V) ∈ D.blocks := by
  have hm : ({c, x} : Finset V) ∈ profile U D.blocks := by
    rw [h, Multiset.mem_add]
    exact Or.inr (Multiset.mem_map_of_mem _ hx)
  obtain ⟨t, ht, he⟩ := Multiset.mem_map.mp hm
  have hct : c ∈ t := (mem_inter.mp (he.symm ▸ mem_insert_self c {x})).1
  have hxt : x ∈ t := (mem_inter.mp (he.symm ▸ mem_insert_of_mem (mem_singleton_self x))).1
  obtain ⟨w, hwc, hwx, rfl⟩ := Colouring.exists_third (D.triple ht) hct hxt
    (mem_erase.mp (hS hx)).1.symm
  refine ⟨w, fun hw => ?_, ht⟩
  have hwi : w ∈ ({c, x, w} : Finset V) ∩ U := mem_inter.mpr ⟨by simp, hw⟩
  rw [he] at hwi
  simp [hwc, hwx] at hwi

/-- Run the augmentation with the fresh point kept in the ambient type throughout. -/
private theorem augment {U P : Finset V} {c : V} {B : PSTS V} (hc : c ∈ U)
    (hB : ∀ t ∈ B.blocks, c ∉ t) (hP : P ⊆ U.erase c) (hcap : P.card ≤ Uᶜ.card)
    (hpos : ∀ x ∈ U.erase c, 0 < degree (cross B.leave U) x)
    (htwo : ∀ x ∈ P, 2 ≤ degree (cross B.leave U) x) :
    ∃ D : PSTS V, profile U D.blocks = profile U B.blocks + spokes c P := by
  suffices H : ∀ S ⊆ P, ∃ D : PSTS V, profile U D.blocks = profile U B.blocks + spokes c S by
    exact H P Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨B, by simp [spokes]⟩
  | @insert b S hbS ih =>
    intro hins
    have hbP := hins (mem_insert_self b S)
    have hb := mem_erase.mp (hP hbP)
    have hSP : S ⊆ P := (subset_insert _ _).trans hins
    have hS := hSP.trans hP
    obtain ⟨D, hD⟩ := ih hSP
    have hShape {t : Finset V} (ht : t ∈ D.blocks) (hct : c ∈ t) :=
      dummy_shape hc hS hB hD ht hct
    have hRep := Repacking.of_profile (omit_eq hc hB hD)
    have hbc : Leave D.blocks b c := by
      refine ⟨hb.1, ?_⟩
      rintro ⟨t, ht, hbt, hct⟩
      obtain ⟨x, hx, w, hw, rfl⟩ := hShape ht hct
      have hbw : b ≠ w := fun e => hw (e ▸ hb.2)
      have hbx : b = x := by simpa [hb.1, hbw] using hbt
      exact hbS (hbx.symm ▸ hx)
    -- Passing from the dummy-free packing to D can consume at most one cross pair at x.
    have hOld (x : V) (hx : x ∈ U.erase c) : ∃ w, w ∉ U ∧ Leave D.blocks x w := by
      let N := neighborsWithin (withoutPoint D c).leave Uᶜ x
      have hN : N.card = degree (cross B.leave U) x :=
        (degree_eq (withoutPoint D c) (mem_erase.mp hx).2).symm.trans
          (hRep.degree_cross (mem_erase.mp hx).2)
      by_contra hfree
      have blocked (w : V) (hw : w ∈ N) : ∃ t ∈ D.blocks, x ∈ t ∧ w ∈ t ∧ c ∈ t := by
        obtain ⟨hwU, hl⟩ := mem_neighborsWithin.mp hw
        have hu : Used D.blocks x w := by
          by_contra hu
          exact hfree ⟨w, mem_compl.mp hwU, hl.1, hu⟩
        obtain ⟨t, ht, hxt, hwt⟩ := hu
        refine ⟨t, ht, hxt, hwt, ?_⟩
        by_contra hct
        exact hl.2 ⟨t, mem_filter.mpr ⟨ht, hct⟩, hxt, hwt⟩
      obtain ⟨w, hw⟩ := card_pos.mp (hN.symm ▸ hpos x hx)
      obtain ⟨t, ht, hxt, hwt, hct⟩ := blocked w hw
      obtain ⟨z, hz, v, hv, rfl⟩ := hShape ht hct
      have hx' := mem_erase.mp hx
      have hxv : x ≠ v := fun e => hv (e ▸ hx'.2)
      have hxz : x = z := by simpa [hx'.1, hxv] using hxt
      have hle : N.card ≤ 1 := by
        apply card_le_one.mpr
        intro w₁ hw₁ w₂ hw₂
        obtain ⟨t₁, ht₁, hxt₁, hw₁t, hct₁⟩ := blocked w₁ hw₁
        obtain ⟨t₂, ht₂, hxt₂, hw₂t, hct₂⟩ := blocked w₂ hw₂
        have e₁ := D.pair_unique ht₁ ht hx'.1 hxt₁ hct₁ hxt hct
        have e₂ := D.pair_unique ht₂ ht hx'.1 hxt₂ hct₂ hxt hct
        rw [e₁] at hw₁t
        rw [e₂] at hw₂t
        have only (y : V) (hy : y ∈ N) (hyt : y ∈ ({c, z, v} : Finset V)) : y = v := by
          have hyU := mem_compl.mp (mem_neighborsWithin.mp hy).1
          have hyc : y ≠ c := fun e => hyU (e.symm ▸ hc)
          have hyz : y ≠ z := fun e => hyU (e.symm ▸ (mem_erase.mp (hS hz)).2)
          simpa [hyc, hyz] using hyt
        exact (only _ hw₁ hw₁t).trans (only _ hw₂ hw₂t).symm
      exact (Nat.not_succ_le_self 1) ((htwo x (hSP (hxz.symm ▸ hz))).trans (hN ▸ hle))
    -- A W point outside the image of the current spokes is unused at c.
    have hFresh : ∃ w, w ∉ U ∧ Leave D.blocks c w := by
      classical
      choose f hfU hfD using fun x : S => dummy_witness hS hD x.property
      let I : Finset V := univ.image f
      have hI : I.card ≤ S.card := by
        simpa [I] using (card_image_le (s := (univ : Finset S)) (f := f))
      have hcap' : (insert b S).card ≤ Uᶜ.card := (card_le_card hins).trans hcap
      have hlt : I.card < Uᶜ.card := hI.trans_lt ((card_lt_card (ssubset_insert hbS)).trans_le hcap')
      obtain ⟨w, hwU, hwI⟩ := exists_mem_notMem_of_card_lt_card hlt
      have hw := mem_compl.mp hwU
      refine ⟨w, hw, fun e => hw (e ▸ hc), ?_⟩
      rintro ⟨t, ht, hct, hwt⟩
      obtain ⟨x, hx, v, hv, rfl⟩ := hShape ht hct
      let a : S := ⟨x, hx⟩
      have he := D.pair_unique ht (hfD a) (mem_erase.mp (hS hx)).1.symm
        (by simp : c ∈ ({c, x, v} : Finset V)) (by simp : x ∈ ({c, x, v} : Finset V))
        (by simp : c ∈ ({c, x, f a} : Finset V)) (by simp : x ∈ ({c, x, f a} : Finset V))
      rw [he] at hwt
      have hwc : w ≠ c := fun e => hw (e.symm ▸ hc)
      have hwa : w ≠ a.val := fun e => hw (e.symm ▸ (mem_erase.mp (hS hx)).2)
      have eq : w = f a := by simpa [hwc, hwa] using hwt
      exact hwI (mem_image.mpr ⟨a, mem_univ _, eq.symm⟩)
    obtain ⟨a₀, ha₀, hca₀⟩ := hFresh
    obtain ⟨a₁, ha₁, hba₁⟩ := hOld b (hP hbP)
    obtain ⟨E, hE, hnot, hp⟩ := lemma_4_3 (U := U) (B := D.blocks) ⟨D, rfl⟩
      ha₁ hb.2 hba₁.symm hbc (fun e => ha₁ (e.symm ▸ hc)) (by
        intro t ht hct
        obtain ⟨x, hx, w, _, rfl⟩ := hShape ht hct
        exact ⟨x, by simp, (mem_erase.mp (hS hx)).1, (mem_erase.mp (hS hx)).2⟩)
      (by
        intro x hx
        by_cases e : x = c
        · subst x
          exact ⟨a₀, ha₀, hca₀⟩
        · exact hOld x (mem_erase.mpr ⟨e, hx⟩)) ha₀ hca₀
    obtain ⟨D', he⟩ := hE
    refine ⟨D', ?_⟩
    have hpart : ({a₁, b, c} : Finset V) ∩ U = {c, b} := by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hx⟩
        · exact (ha₁ hx).elim
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr rfl), hc⟩
        · exact ⟨Or.inr (Or.inl rfl), hb.2⟩
    rw [he]
    calc
      profile U (insert {a₁, b, c} E) = {c, b} ::ₘ profile U E := by
        rw [profile, ← Finset.cons_eq_insert _ _ hnot, Finset.cons_val, Multiset.map_cons, hpart]
        rfl
      _ = profile U B.blocks + spokes c (insert b S) := by
        rw [hp, hD]
        unfold spokes
        rw [← Finset.cons_eq_insert _ _ hbS, Finset.cons_val, Multiset.map_cons, Multiset.add_cons]

private abbrev mapBlocks {X Y : Type*} (e : X ↪ Y) (B : Finset (Finset X)) :
    Finset (Finset Y) := B.map ⟨Finset.map e, Finset.map_injective e⟩

private theorem unmap_isPSTS {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (e : X ↪ Y) {B : Finset (Finset X)} (h : IsPSTS (mapBlocks e B)) : IsPSTS B := by
  obtain ⟨D, hD⟩ := h
  have pair {t : Finset X} (ht : t ∈ B) : t.map e ∈ D.blocks :=
    hD.symm ▸ mem_map.mpr ⟨t, ht, rfl⟩
  refine ⟨⟨B, ?_, ?_⟩, rfl⟩
  · intro t ht
    simpa using D.triple (pair ht)
  · intro s t x y hs ht hne hxs hys hxt hyt
    exact Finset.map_injective e (D.pair_unique (pair hs) (pair ht)
      (e.injective.ne hne) (mem_map_of_mem _ hxs) (mem_map_of_mem _ hys)
      (mem_map_of_mem _ hxt) (mem_map_of_mem _ hyt))

private def someEmb : V ↪ Option V := ⟨some, by intro x y; simp⟩

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem someEmb_apply (x : V) : someEmb x = some x := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem some_mem_map (S : Finset V) (x : V) :
    some x ∈ S.map someEmb ↔ x ∈ S := mem_map' someEmb

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem none_notMem_map (S : Finset V) : none ∉ S.map someEmb := by
  simp [Finset.mem_map]

omit [Fintype V] in
private theorem some_mem_ext (U : Finset V) (x : V) :
    some x ∈ insert none (U.map someEmb) ↔ x ∈ U := by
  simp

private theorem map_option_compl (U : Finset V) :
    Uᶜ.map someEmb = (insert none (U.map someEmb))ᶜ := by
  ext y
  cases y with
  | none => simp
  | some x => simp

omit [Fintype V] in
private theorem profile_option (U : Finset V) (B : Finset (Finset V)) :
    profile (insert none (U.map someEmb)) (mapBlocks someEmb B) =
      (profile U B).map (Finset.map someEmb) := by
  simp only [profile, mapBlocks, map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro t ht
  ext y
  cases y with
  | none => simp
  | some x => simp

omit [Fintype V] [DecidableEq V] in
private theorem leave_option {B : PSTS V} {x y : V} :
    Leave (mapBlocks someEmb B.blocks) (some x) (some y) ↔ Leave B.blocks x y :=
  and_congr (not_congr someEmb.injective.eq_iff)
    (not_congr (AHM.covered_mapPSTS_iff (B := B) (f := someEmb) (x := x) (y := y)))

private theorem cross_option {B : PSTS V} {A : PSTS (Option V)}
    (hA : A.blocks = mapBlocks someEmb B.blocks) {U : Finset V} {x : V} (hx : x ∈ U) :
    degree (cross A.leave (insert none (U.map someEmb))) (some x) = degree (cross B.leave U) x := by
  rw [degree_eq A ((some_mem_ext U x).mpr hx), degree_eq B hx]
  have h : (neighborsWithin B.leave Uᶜ x).map someEmb =
      neighborsWithin A.leave (insert none (U.map someEmb))ᶜ (some x) := by
    ext y
    cases y with
    | none => simp
    | some y =>
      have hm : some y ∈ (neighborsWithin B.leave Uᶜ x).map someEmb ↔
          y ∈ neighborsWithin B.leave Uᶜ x := by simp
      rw [hm, mem_neighborsWithin, mem_neighborsWithin, mem_compl, mem_compl, some_mem_ext]
      change (y ∉ U ∧ Leave B.blocks x y) ↔ (y ∉ U ∧ Leave A.blocks (some x) (some y))
      rw [hA, leave_option]
  rw [← h, card_map]

private theorem exists_unlift (D : PSTS (Option V)) :
    ∃ C : PSTS V, (withoutPoint D none).blocks = mapBlocks someEmb C.blocks := by
  let drop (t : Finset (Option V)) := univ.filter (fun x : V => some x ∈ t)
  let C₀ := (withoutPoint D none).blocks.image drop
  have h : mapBlocks someEmb C₀ = (withoutPoint D none).blocks := by
    have cancel (t : Finset (Option V)) (ht : t ∈ (withoutPoint D none).blocks) :
        (drop t).map someEmb = t := by
      have hn := (mem_filter.mp ht).2
      ext x
      cases x with
      | none => simp [someEmb, hn]
      | some x => simp [drop]
    ext t
    constructor
    · intro ht
      obtain ⟨s, hs, rfl⟩ := mem_map.mp ht
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
      change (drop a).map someEmb ∈ (withoutPoint D none).blocks
      rwa [cancel a ha]
    · intro ht
      exact mem_map.mpr ⟨drop t, mem_image.mpr ⟨t, ht, rfl⟩, cancel t ht⟩
  obtain ⟨C, hC⟩ := unmap_isPSTS someEmb ⟨withoutPoint D none, h.symm⟩
  exact ⟨C, hC.symm ▸ h.symm⟩

end L66

open L66 in
/-- Lemma 6.6. A repacking has distinct cross-leave neighbours for all points of `P`. -/
theorem lemma_6_6 (B : PSTS V) {U P : Finset V} (hP : P ⊆ U) (hcap : P.card ≤ Uᶜ.card)
    (hpos : ∀ x ∈ U, 0 < degree (cross B.leave U) x)
    (htwo : ∀ x ∈ P, 2 ≤ degree (cross B.leave U) x) :
    ∃ C : PSTS V, Repacking U B C ∧
      ∃ f : P ↪ V, ∀ x : P, f x ∉ U ∧ C.leave.Adj x (f x) := by
  classical
  let U' := insert none (U.map someEmb)
  let P' := P.map someEmb
  have hc : none ∈ U' := mem_insert_self _ _
  have hP' : P' ⊆ U'.erase none := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact mem_erase.mpr ⟨Option.some_ne_none _, (some_mem_ext U y).mpr (hP hy)⟩
  let A := AHM.mapPSTS B someEmb
  have hA : A.blocks = mapBlocks someEmb B.blocks := rfl
  have hA₀ : ∀ t ∈ A.blocks, none ∉ t := by
    intro t ht
    rw [hA] at ht
    obtain ⟨s, _, rfl⟩ := mem_map.mp ht
    simp
  obtain ⟨D, hD⟩ := augment hc hA₀ hP' (by simpa only [P', U', ← map_option_compl, card_map] using hcap)
    (by
      intro x hx
      cases x with
      | none => exact ((mem_erase.mp hx).1 rfl).elim
      | some x =>
        rw [cross_option hA ((some_mem_ext U x).mp (mem_erase.mp hx).2)]
        exact hpos x ((some_mem_ext U x).mp (mem_erase.mp hx).2))
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      change 2 ≤ degree (cross A.leave (insert none (U.map someEmb))) (some y)
      rw [cross_option hA (hP hy)]
      exact htwo y hy)
  obtain ⟨C, hC⟩ := exists_unlift D
  have hprof := omit_eq hc hA₀ hD
  rw [hC, hA] at hprof
  change profile (insert none (U.map someEmb)) (mapBlocks someEmb C.blocks) =
    profile (insert none (U.map someEmb)) (mapBlocks someEmb B.blocks) at hprof
  rw [profile_option, profile_option] at hprof
  have hrep : Repacking U B C := Repacking.of_profile
    (Multiset.map_injective (Finset.map_injective someEmb) hprof)
  have H (x : P) : ∃ w : V, w ∉ U ∧ ({none, some x.val, some w} : Finset (Option V)) ∈ D.blocks := by
    obtain ⟨w, hw, ht⟩ := dummy_witness hP' hD (mem_map_of_mem _ x.property)
    cases w with
    | none => exact (hw hc).elim
    | some w => exact ⟨w, fun h => hw ((some_mem_ext U w).mpr h), ht⟩
  choose f hfU hfD using H
  have hfx (x : P) : x.val ≠ f x := fun e => hfU x (e ▸ hP x.property)
  refine ⟨C, hrep, ⟨f, ?_⟩, ?_⟩
  · intro x y he
    apply Subtype.ext
    have ht := D.pair_unique (hfD x) (hfD y)
      (Option.some_ne_none (f x)).symm (by simp) (by simp) (by simp) (by simp [he])
    have hx : some x.val ∈ ({none, some y.val, some (f y)} : Finset (Option V)) := ht ▸ (by simp)
    simpa [← he, hfx x] using hx
  · intro x
    refine ⟨hfU x, ?_⟩
    apply (leave_option (B := C)).mp
    rw [← hC]
    refine ⟨someEmb.injective.ne (hfx x), ?_⟩
    rintro ⟨t, ht, hxt, hwt⟩
    obtain ⟨htD, hn⟩ := mem_filter.mp ht
    have he := D.pair_unique htD (hfD x) (someEmb.injective.ne (hfx x))
      hxt hwt (by simp) (by simp)
    exact hn (he.symm ▸ (by simp))

#print axioms BryantHorsley.Repacking.of_profile
#print axioms BryantHorsley.lemma_6_6

end BryantHorsley
