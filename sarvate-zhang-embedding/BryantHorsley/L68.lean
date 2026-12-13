module

public import BryantHorsley.SGood
public import BryantHorsley.L66

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

open Finset BryantHorsley.Graph SG

private theorem matching_fan {X : Type*} [Fintype X] [DecidableEq X]
    {C : PSTS X} {U : Finset X} {a : X} (ha : a ∈ U)
    (hfull : dX C.leave U a = Uᶜ.card)
    {f : neighborsWithin C.leave U a ↪ X}
    (hm : ∀ p, f p ∉ U ∧ C.leave.Adj p (f p)) :
    ∃ D : PSTS X, C.blocks ⊆ D.blocks ∧
      (∀ x y, D.leave.Adj x y → C.leave.Adj x y) ∧
      (∀ x ∈ U, ∀ y ∈ U, D.leave.Adj x y ↔ C.leave.Adj x y ∧ x ≠ a ∧ y ≠ a) ∧
      (∀ x ∈ U, fv D.leave U x = fv C.leave U x) ∧
      (∀ x ∈ U, x ≠ a → x ∉ neighborsWithin C.leave U a →
        dX D.leave U x = dX C.leave U x ∧ dU D.leave U x = dU C.leave U x) := by
  classical
  let P := neighborsWithin C.leave U a
  have hp (p : P) := mem_neighborsWithin.mp p.property
  have hpne (p : P) : (p : X) ≠ a := (hp p).2.ne.symm
  let T (p : P) : Finset X := {a, (p : X), f p}
  have htU (p : P) {x : X} (hx : x ∈ U) : x ∈ T p ↔ x = a ∨ x = (p : X) := by
    have hn : x ≠ f p := fun he => (hm p).1 (he ▸ hx)
    simp [T, hn]
  have htW (p : P) {x : X} (hx : x ∉ U) : x ∈ T p ↔ x = f p := by
    have hna : x ≠ a := fun he => hx (he ▸ ha)
    have hnp : x ≠ (p : X) := fun he => hx (he ▸ (hp p).1)
    simp [T, hna, hnp]
  have hup {p q : P} {x : X} (hn : x ≠ a) (hxp : x ∈ T p) (hxq : x ∈ T q) : p = q := by
    by_cases hx : x ∈ U
    · exact Subtype.ext (((htU p hx).mp hxp).resolve_left hn |>.symm.trans
        (((htU q hx).mp hxq).resolve_left hn))
    · exact f.injective (((htW p hx).mp hxp).symm.trans ((htW q hx).mp hxq))
  let F : PSTS X :=
    { blocks := univ.image T
      triple := by
        intro t ht
        obtain ⟨p, -, rfl⟩ := mem_image.mp ht
        have haf : a ≠ f p := fun he => (hm p).1 (he ▸ ha)
        have hpf : (p : X) ≠ f p := (hm p).2.ne
        simp [T, card_insert_of_notMem, (hpne p).symm, haf, hpf]
      pair_unique := by
        intro s t x y hs ht hxy hxs hys hxt hyt
        obtain ⟨p, -, rfl⟩ := mem_image.mp hs
        obtain ⟨q, -, rfl⟩ := mem_image.mp ht
        apply congrArg T
        by_cases hxa : x = a
        · exact hup (by simpa [hxa] using hxy.symm) hys hyt
        · exact hup hxa hxs hxt }
  have hfc {x y : X} : F.Covered x y ↔ ∃ p : P, x ∈ T p ∧ y ∈ T p := by
    constructor
    · rintro ⟨t, ht, hx, hy⟩
      obtain ⟨p, -, rfl⟩ := mem_image.mp ht
      exact ⟨p, hx, hy⟩
    · rintro ⟨p, hx, hy⟩
      exact ⟨T p, mem_image.mpr ⟨p, mem_univ _, rfl⟩, hx, hy⟩
  have hfull' : neighborsWithin C.leave Uᶜ a = Uᶜ :=
    eq_of_subset_of_card_le (fun _ h => (mem_neighborsWithin.mp h).1) hfull.ge
  have haf (p : P) : C.leave.Adj a (f p) := by
    have he : f p ∈ neighborsWithin C.leave Uᶜ a := by rw [hfull']; exact mem_compl.mpr (hm p).1
    exact (mem_neighborsWithin.mp he).2
  have hfree (x y : X) (hxy : x ≠ y) (hc : C.Covered x y) (hf : F.Covered x y) : False := by
    obtain ⟨p, hx, hy⟩ := hfc.mp hf
    have hnp := (hp p).2
    have hnf := haf p
    have hpf := (hm p).2
    simp only [T, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact hxy rfl | exact ((PSTS.leave_adj C _ _).mp hnp).2 hc |
        exact ((PSTS.leave_adj C _ _).mp hnp.symm).2 hc | exact ((PSTS.leave_adj C _ _).mp hnf).2 hc |
        exact ((PSTS.leave_adj C _ _).mp hnf.symm).2 hc | exact ((PSTS.leave_adj C _ _).mp hpf).2 hc |
        exact ((PSTS.leave_adj C _ _).mp hpf.symm).2 hc
  let D := AHM.unionPSTS C F hfree
  have hleave (x y : X) : D.leave.Adj x y ↔ C.leave.Adj x y ∧ ¬ F.Covered x y := by
    rw [PSTS.leave_adj, PSTS.leave_adj, AHM.covered_unionPSTS]
    tauto
  have hUU (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) :
      D.leave.Adj x y ↔ C.leave.Adj x y ∧ x ≠ a ∧ y ≠ a := by
    rw [hleave, hfc]
    simp only [htU _ hx, htU _ hy]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_, ?_⟩
      · rintro rfl
        exact hn ⟨⟨y, mem_neighborsWithin.mpr ⟨hy, h⟩⟩, Or.inl rfl, Or.inr rfl⟩
      · rintro rfl
        exact hn ⟨⟨x, mem_neighborsWithin.mpr ⟨hx, h.symm⟩⟩, Or.inr rfl, Or.inl rfl⟩
    · rintro ⟨h, hxa, hya⟩
      refine ⟨h, ?_⟩
      rintro ⟨p, hxp, hyp⟩
      exact h.ne ((hxp.resolve_left hxa).trans (hyp.resolve_left hya).symm)
  have hUX (x : X) (hx : x ∈ U) (y : X) (hy : y ∉ U) :
      D.leave.Adj x y ↔ C.leave.Adj x y ∧ ¬ ∃ p : P, (x = a ∨ x = (p : X)) ∧ y = f p := by
    rw [hleave, hfc]
    simp only [htU _ hx, htW _ hy]
  have hUerase (x : X) (hx : x ∈ U) (hxa : x ≠ a) :
      neighborsWithin D.leave U x = (neighborsWithin C.leave U x).erase a := by
    ext y
    by_cases hy : y ∈ U
    · simp only [mem_neighborsWithin, hy, true_and, mem_erase, hUU x hx y hy]
      tauto
    · simp [mem_neighborsWithin, hy]
  have hXsame (x : X) (hx : x ∈ U) (hxa : x ≠ a) (hn : x ∉ P) :
      neighborsWithin D.leave Uᶜ x = neighborsWithin C.leave Uᶜ x := by
    ext y
    by_cases hy : y ∈ U
    · simp [mem_neighborsWithin, hy]
    · simp only [mem_neighborsWithin, mem_compl, hy, not_false_eq_true, true_and,
        hUX x hx y hy, hxa, false_or]
      exact ⟨And.left, fun h => ⟨h, fun ⟨p, hp', _⟩ => hn (hp'.symm ▸ p.property)⟩⟩
  have hUnot (x : X) (hx : x ∈ U) (hn : x ∉ P) : a ∉ neighborsWithin C.leave U x :=
    fun h => hn (mem_neighborsWithin.mpr ⟨hx, (mem_neighborsWithin.mp h).2.symm⟩)
  refine ⟨D, fun _ ht => mem_union_left _ ht, fun x y h => ((hleave x y).mp h).1, hUU, ?_, ?_⟩
  · intro x hx
    by_cases hxa : x = a
    · subst x
      have hU0 : neighborsWithin D.leave U a = ∅ := by
        ext y
        simp only [mem_neighborsWithin, notMem_empty, iff_false]
        exact fun h => ((hUU a ha y h.1).mp h.2).2.1 rfl
      have hX : neighborsWithin D.leave Uᶜ a = Uᶜ \ univ.map f := by
        ext y
        by_cases hy : y ∈ U
        · simp [mem_neighborsWithin, hy]
        · have hy' : y ∈ neighborsWithin C.leave Uᶜ a := by rw [hfull']; exact mem_compl.mpr hy
          have hadj := (mem_neighborsWithin.mp hy').2
          simp only [mem_neighborsWithin, mem_sdiff, mem_compl, hy, not_false_eq_true,
            true_and, hUX a ha y hy, hadj, true_or, mem_map, mem_univ]
          exact not_congr (exists_congr fun _ => eq_comm)
      have hsub : univ.map f ⊆ Uᶜ := by
        intro y hy
        obtain ⟨p, -, rfl⟩ := mem_map.mp hy
        exact mem_compl.mpr (hm p).1
      have hc := card_sdiff_add_card_eq_card hsub
      rw [card_map, card_univ] at hc
      have hcard : Fintype.card P = dU C.leave U a := Fintype.card_coe P
      rw [hcard] at hc
      unfold fv dU dX
      rw [hU0, hX, hfull', card_empty]
      unfold dU at hc
      omega
    · by_cases hp' : x ∈ P
      · let p : P := ⟨x, hp'⟩
        have hX : neighborsWithin D.leave Uᶜ x = (neighborsWithin C.leave Uᶜ x).erase (f p) := by
          ext y
          by_cases hy : y ∈ U
          · simp [mem_neighborsWithin, hy]
          · simp only [mem_neighborsWithin, mem_compl, hy, not_false_eq_true, true_and,
              mem_erase, hUX x hx y hy, hxa, false_or]
            have he : (∃ q : P, x = (q : X) ∧ y = f q) ↔ y = f p := by
              constructor
              · rintro ⟨q, hq, rfl⟩
                exact congrArg f (Subtype.ext hq.symm)
              · exact fun h => ⟨p, rfl, h⟩
            rw [he, and_comm]
        have h1 : a ∈ neighborsWithin C.leave U x :=
          mem_neighborsWithin.mpr ⟨ha, (hp p).2.symm⟩
        have h2 : f p ∈ neighborsWithin C.leave Uᶜ x :=
          mem_neighborsWithin.mpr ⟨mem_compl.mpr (hm p).1, (hm p).2⟩
        have hp1 := card_pos.mpr ⟨_, h1⟩
        have hp2 := card_pos.mpr ⟨_, h2⟩
        unfold fv dU dX
        rw [hUerase x hx hxa, hX, card_erase_of_mem h1, card_erase_of_mem h2]
        omega
      · unfold fv dU dX
        rw [hUerase x hx hxa, erase_eq_of_notMem (hUnot x hx hp'), hXsame x hx hxa hp']
  · intro x hx hxa hn
    exact ⟨congrArg Finset.card (hXsame x hx hxa hn),
      congrArg Finset.card ((hUerase x hx hxa).trans (erase_eq_of_notMem (hUnot x hx hn)))⟩

/-- Lemma 6.8. Move a point of internal leave degree `w - 1` into `S`,
keeping the same ambient point set and embedding map. -/
theorem lemma_6_8 {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {A : PSTS V} {e : V ↪ X} {U S : Finset X} {B : PSTS X}
    (_hu : 9 ≤ Fintype.card V) (h : SGood A e U B S) {a : X} (ha : a ∈ U \ S)
    (hd : dU B.leave U a = Uᶜ.card - 1) : ∃ D : PSTS X, SGood A e U D (insert a S) := by
  classical
  obtain ⟨haU, haS⟩ := mem_sdiff.mp ha
  let P := neighborsWithin B.leave U a
  have hpS : P ⊆ S := by
    intro x hx
    obtain ⟨hxU, hax⟩ := mem_neighborsWithin.mp hx
    exact by_contra fun hxS => h.c6 a haU x hxU haS hxS hax
  have hw : 1 ≤ Uᶜ.card := by have := h.c3.1; omega
  have hpos (x : X) (hx : x ∈ U) : 0 < degree (cross B.leave U) x := by
    rw [degree_cross_eq B.leave hx]
    by_cases hs : x ∈ S
    · have := h.c11 x hs
      unfold fv at this
      omega
    · rw [h.c8 x hx hs]; exact hw
  have htwo (x : X) (hx : x ∈ P) : 2 ≤ degree (cross B.leave U) x := by
    obtain ⟨hxU, hax⟩ := mem_neighborsWithin.mp hx
    rw [degree_cross_eq B.leave hxU]
    have h1 := h.c11 x (hpS hx)
    have h2 : 0 < dU B.leave U x := card_pos.mpr ⟨a, mem_neighborsWithin.mpr ⟨haU, hax.symm⟩⟩
    unfold fv at h1
    omega
  obtain ⟨C, hr, f, hf⟩ := lemma_6_6 B (hpS.trans h.hS) (by change dU B.leave U a ≤ _; omega) hpos htwo
  have hP : neighborsWithin C.leave U a = P := hr.neighbors_inside haU
  have hc := h.repack hr
  have hmatch : ∃ g : neighborsWithin C.leave U a ↪ X,
      ∀ p : neighborsWithin C.leave U a, g p ∉ U ∧ C.leave.Adj p (g p) := by
    rw [hP]; exact ⟨f, hf⟩
  obtain ⟨g, hg⟩ := hmatch
  obtain ⟨D, hb, hsub, hUU, hfv, hsame⟩ := matching_fan haU (hc.c8 a haU haS) hg
  have h1 : fv C.leave U a = 1 := by
    unfold fv
    rw [hc.c8 a haU haS, repack_dU hr haU, hd]
    omega
  have hcap : (1 : ℤ) < (Fintype.card V : ℤ) + 1 - Uᶜ.card := by
    have := hc.c3.2
    omega
  have hsne (x : X) (hx : x ∉ insert a S) : x ≠ a ∧ x ∉ S := by
    simpa only [mem_insert, not_or] using hx
  have hsame' (x : X) (hx : x ∈ U) (hxS : x ∉ insert a S) :=
    hsame x hx (hsne x hxS).1 (by rw [hP]; exact fun hp => (hsne x hxS).2 (hpS hp))
  have hsum : ∑ x ∈ U, fv D.leave U x = ∑ x ∈ U, fv C.leave U x :=
    sum_congr rfl hfv
  have expand (E : PSTS X) : ∑ x ∈ U, fv E.leave U x =
      ((∑ x ∈ U, dX E.leave U x : ℕ) : ℤ) - ((∑ x ∈ U, dU E.leave U x : ℕ) : ℤ) := by
    simp only [fv, sum_sub_distrib, Nat.cast_sum]
  rw [expand, expand] at hsum
  have hS' : insert a S ⊆ U := insert_subset haU hc.hS
  refine ⟨D, ?_⟩
  refine
    { hU := hc.hU, emb := fun t ht => hb (hc.emb t ht), hS := hS',
      c1 := hc.c1, c2 := hc.c2, c3 := hc.c3, c4 := hc.c4.trans (card_le_card (subset_insert _ _)),
      c5 := ?_, c6 := ?_, c7 := fun x hx y hy hxy => hc.c7 x hx y hy (hsub x y hxy),
      c8 := fun x hx hs => (hsame' x hx hs).1.trans (hc.c8 x hx (hsne x hs).2),
      c9 := ?_, c10 := ?_, c11 := ?_, c12 := ?_,
      c13 := fun x hx hs => (hsame' x hx hs).2.symm ▸ hc.c13 x hx (hsne x hs).2 }
  · intro b c
    rw [hUU _ (hc.mem_U b) _ (hc.mem_U c), hc.c5 b c]
    simp only [mem_insert]
    constructor
    · tauto
    · rintro ⟨hl, hn⟩
      have haux (x y : V) (hy : e y = a) (hxy : A.leave.Adj y x) :
          e x ∈ S := by
        have hh : C.leave.Adj (e y) (e x) := (hc.c5 y x).mpr ⟨hxy, fun hh => haS (hy ▸ hh.1)⟩
        rw [hy] at hh
        apply hpS
        rw [← hP]
        exact mem_neighborsWithin.mpr ⟨hc.mem_U x, hh⟩
      have hb' : e b ≠ a := by
        intro he
        exact hn ⟨Or.inl he, Or.inr (haux c b he hl)⟩
      have hc' : e c ≠ a := by
        intro he
        exact hn ⟨Or.inr (haux b c he hl.symm), Or.inl he⟩
      exact ⟨⟨hl, fun hh => hn ⟨Or.inr hh.1, Or.inr hh.2⟩⟩, hb', hc'⟩
  · intro x hx y hy hxS hyS hxy
    exact hc.c6 x hx y hy (hsne x hxS).2 (hsne y hyS).2 (hsub x y hxy)
  · have hC := hc.sum_form
    rw [← sum_dX, ← sum_dU]
    omega
  · intro x hx
    rw [hfv x (hS' hx)]
    rcases mem_insert.mp hx with rfl | hx
    · rw [h1]; exact hcap.le
    · exact hc.c10 x hx
  · intro x hx
    rw [hfv x (hS' hx)]
    rcases mem_insert.mp hx with rfl | hx
    · rw [h1]
    · exact hc.c11 x hx
  · have he : (insert a S).filter (fun x => fv D.leave U x = (Fintype.card V : ℤ) + 1 - Uᶜ.card) =
        S.filter (fun x => fv C.leave U x = (Fintype.card V : ℤ) + 1 - Uᶜ.card) := by
      ext x
      by_cases hx : x ∈ U
      · rw [mem_filter, mem_filter, hfv x hx, mem_insert]
        constructor
        · rintro ⟨rfl | hs, heq⟩
          · rw [h1] at heq; exact (hcap.ne heq).elim
          · exact ⟨hs, heq⟩
        · rintro ⟨hs, heq⟩; exact ⟨Or.inr hs, heq⟩
      · exact iff_of_false (fun hs => hx (hS' (mem_filter.mp hs).1))
          (fun hs => hx (hc.hS (mem_filter.mp hs).1))
    rw [he]
    exact hc.c12

#print axioms lemma_6_8

end BryantHorsley
