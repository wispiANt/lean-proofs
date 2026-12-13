module

public import Alspach.O5Odd
public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

/-!
# O5, `n` even: V Lemma 44 (`nEvenOneHamMany5s`)

V (Bryant–Horsley–Pettersson, arXiv:1204.3709), Lemma 44: if `n` is even and `(M, 5^{2n-9}, n)` is
an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an `(M, 5^{2n-9}, n)`-decomposition.

Vertices `U ⊕ Fin 4`, `|U| = n - 4`: `inr 0 = ∞†₁`, `inr 1 = ∞†₂`, `inr 2 = ∞₁`, `inr 3 = ∞₂`.
The construction is V's: Lemma 42 (SD) on `U`; the 1-factor `I + {∞₁∞†₂, ∞₂∞†₁}`; the Hamilton cycle
`P₁ ∪ [x, ∞₁, ∞†₁, ∞†₂, ∞₂, y]`; the 5-cycle `P₂ ∪ [x, ∞₂, ∞₁, y]`; the triangles `∞†ᵢ a b` over the two
matchings `I†₁, I†₂` of the `u`-cycle `B`; Lemma 20 on `∞ᵢ ∨ (Cᵢ ∪ Iᵢ)`. Then Lemma 41 (`even_lemma41`),
Lemma 25 (the degree-only `O5.even_2_15` below)
until the leave is 4-regular on `U`, Petersen's theorem (`two_factor`, proved here by orienting the
cycles of Lemma 39 and Hall's theorem), and Lemma 20 at `∞†₁` and `∞†₂` (`apex_convert`, twice).
-/

open SimpleGraph Finset

namespace Alspach
namespace O5

/-! ## Petersen's 2-factor theorem for 4-regular graphs -/

section Petersen

variable {V : Type*} [DecidableEq V]

/-- The darts of a list of cycles: each edge `c[i] c[i+1]` oriented along its cycle. -/
def darts (A : List (List V)) : List (V × V) := A.flatMap (fun c => c.zip (c.rotate 1))

theorem edgesOf_eq_darts (A : List (List V)) :
    edgesOf A = (darts A).map (fun p => s(p.1, p.2)) := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    rw [edgesOf_cons, darts, List.flatMap_cons, List.map_append, ← darts, ← ih]
    rfl

theorem countP_fst_snd (A : List (List V)) (v : V) :
    (darts A).countP (fun d => decide (d.1 = v)) = (darts A).countP (fun d => decide (d.2 = v)) := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    simp only [darts, List.flatMap_cons, List.countP_append] at ih ⊢
    rw [ih]
    congr 1
    have h1 : (c.zip (c.rotate 1)).countP (fun d => decide (d.1 = v)) =
        ((c.zip (c.rotate 1)).map Prod.fst).countP (fun a => decide (a = v)) := by
      rw [List.countP_map]; rfl
    have h2 : (c.zip (c.rotate 1)).countP (fun d => decide (d.2 = v)) =
        ((c.zip (c.rotate 1)).map Prod.snd).countP (fun a => decide (a = v)) := by
      rw [List.countP_map]; rfl
    rw [h1, h2, List.map_fst_zip (by simp), List.map_snd_zip (by simp)]
    exact ((List.rotate_perm c 1).countP_eq _).symm

variable [Fintype V]

/-- **Petersen's theorem** for 4-regular graphs: a loopless edge set `L` on `U` with every vertex
of `U` of degree 4 is the disjoint union of two edge sets that are 2-regular on `U`. -/
theorem two_factor (L : Finset (Sym2 V)) (hL : NoLoop L) (U : Finset V)
    (hLU : ∀ e ∈ L, ∀ x ∈ e, x ∈ U) (h4 : ∀ v ∈ U, deg L v = 4) :
    ∃ H₁ H₂ : Finset (Sym2 V), Disjoint H₁ H₂ ∧ H₁ ∪ H₂ = L ∧
      ∀ v ∈ U, deg H₁ v = 2 ∧ deg H₂ v = 2 := by
  classical
  have hdeg0 : ∀ v, v ∉ U → deg L v = 0 := by
    intro v hv
    unfold deg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hve
    exact hv (hLU e he v hve)
  have hev : ∀ v, Even (deg L v) := by
    intro v
    by_cases hv : v ∈ U
    · rw [h4 v hv]; exact ⟨2, rfl⟩
    · rw [hdeg0 v hv]; exact ⟨0, rfl⟩
  obtain ⟨A, hAc, hAn, hAL, -⟩ := NL.egd_list hL hev
  have hmap := edgesOf_eq_darts A
  have hDn : (darts A).Nodup := by
    rw [hmap] at hAn; exact hAn.of_map _
  have hinj : ∀ d ∈ darts A, ∀ d' ∈ darts A, s(d.1, d.2) = s(d'.1, d'.2) → d = d' := by
    rw [hmap] at hAn
    intro d hd d' hd' h
    exact List.inj_on_of_nodup_map hAn hd hd' h
  -- a dart is an edge of `L`
  have hdL : ∀ d ∈ darts A, s(d.1, d.2) ∈ L := by
    intro d hd
    rw [← hAL]
    exact List.mem_toFinset.2 (by rw [hmap]; exact List.mem_map.2 ⟨d, hd, rfl⟩)
  have hdne : ∀ d ∈ darts A, d.1 ≠ d.2 := by
    intro d hd h
    exact hL _ (hdL d hd) (Sym2.mk_isDiag_iff.2 h)
  set DS := (darts A).toFinset with hDS
  have hcnt : ∀ (p : V × V → Prop) [DecidablePred p],
      (DS.filter p).card = (darts A).countP (fun d => decide (p d)) := by
    intro p _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hDn.filter _)]
    congr 1
    ext d
    simp [hDS]
  -- the degree is twice the out-degree
  have hdegd : ∀ v, deg L v = 2 * (DS.filter (fun d => d.1 = v)).card := by
    intro v
    have hLimg : L = DS.image (fun d => s(d.1, d.2)) := by
      rw [← hAL]
      ext e
      rw [cycs, List.mem_toFinset, hmap, List.mem_map, Finset.mem_image]
      simp only [hDS, List.mem_toFinset]
    unfold deg
    rw [hLimg, Finset.filter_image, Finset.card_image_of_injOn]
    · have hsplit : DS.filter (fun d => v ∈ s(d.1, d.2)) =
          DS.filter (fun d => d.1 = v) ∪ DS.filter (fun d => d.2 = v) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff]
        exact ⟨fun ⟨h, h'⟩ => h'.imp (fun e => ⟨h, e.symm⟩) (fun e => ⟨h, e.symm⟩),
          fun h => h.elim (fun ⟨a, e⟩ => ⟨a, Or.inl e.symm⟩) (fun ⟨a, e⟩ => ⟨a, Or.inr e.symm⟩)⟩
      have hdisj : Disjoint (DS.filter (fun d => d.1 = v)) (DS.filter (fun d => d.2 = v)) := by
        rw [Finset.disjoint_left]
        intro d h1 h2
        rw [Finset.mem_filter, hDS, List.mem_toFinset] at h1 h2
        exact hdne d h1.1 (h1.2.trans h2.2.symm)
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hcnt, hcnt, countP_fst_snd A v]
      ring
    · intro d hd d' hd' h
      simp only [Finset.coe_filter, Set.mem_setOf_eq, hDS, List.mem_toFinset] at hd hd'
      exact hinj d hd.1 d' hd'.1 h
  have hin_eq : ∀ v, (DS.filter (fun d => d.2 = v)).card = (DS.filter (fun d => d.1 = v)).card := by
    intro v; rw [hcnt, hcnt, countP_fst_snd A v]
  have hout2 : ∀ v ∈ U, (DS.filter (fun d => d.1 = v)).card = 2 := by
    intro v hv; have := hdegd v; rw [h4 v hv] at this; omega
  have hin_le : ∀ w, (DS.filter (fun d => d.2 = w)).card ≤ 2 := by
    intro w
    rw [hin_eq]
    by_cases hw : w ∈ U
    · rw [hout2 w hw]
    · have := hdegd w; rw [hdeg0 w hw] at this; omega
  -- Hall's theorem on the out-neighbourhoods
  let t : {v // v ∈ U} → Finset V := fun v => (DS.filter (fun d => d.1 = v.1)).image Prod.snd
  have ht : ∀ v : {v // v ∈ U}, (t v).card = 2 := by
    intro v
    rw [Finset.card_image_of_injOn, hout2 v.1 v.2]
    intro d hd d' hd' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hd hd'
    exact Prod.ext (hd.2.trans hd'.2.symm) h
  have hall : ∀ s : Finset {v // v ∈ U}, s.card ≤ (s.biUnion t).card := by
    intro s
    set T := s.biUnion t
    set S' := s.image Subtype.val
    have hS' : S'.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have h1 : (DS.filter (fun d => d.1 ∈ S')).card = 2 * s.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := DS.filter (fun d => d.1 ∈ S'))
        (t := S') (fun d hd => Finset.mem_coe.2 (Finset.mem_filter.1 hd).2)]
      rw [← hS', Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.filter_filter, ← hout2 w.1 w.2]
      congr 1
      apply Finset.filter_congr
      intro d _
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨h ▸ hv, h⟩
    have h2 : (DS.filter (fun d => d.1 ∈ S')) ⊆ DS.filter (fun d => d.2 ∈ T) := by
      intro d hd
      obtain ⟨hdD, hd1⟩ := Finset.mem_filter.1 hd
      obtain ⟨w, hw, hwd⟩ := Finset.mem_image.1 hd1
      refine Finset.mem_filter.2 ⟨hdD, Finset.mem_biUnion.2 ⟨w, hw, ?_⟩⟩
      exact Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨hdD, hwd.symm⟩, rfl⟩
    have h3 : (DS.filter (fun d => d.2 ∈ T)).card ≤ 2 * T.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := DS.filter (fun d => d.2 ∈ T))
        (t := T) (fun d hd => Finset.mem_coe.2 (Finset.mem_filter.1 hd).2),
        Finset.card_eq_sum_ones T, Finset.mul_sum,
        mul_one]
      apply Finset.sum_le_sum
      intro w hw
      rw [Finset.filter_filter]
      calc (DS.filter (fun d => d.2 ∈ T ∧ d.2 = w)).card
          ≤ (DS.filter (fun d => d.2 = w)).card :=
            Finset.card_le_card (fun d hd => by
              simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.2⟩)
        _ ≤ 2 := hin_le w
    have := Finset.card_le_card h2
    omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  -- `f` is an out-neighbour choice; each vertex is chosen once
  have hfd : ∀ v : {v // v ∈ U}, (v.1, f v) ∈ darts A := by
    intro v
    obtain ⟨d, hd, hdf⟩ := Finset.mem_image.1 (hft v)
    obtain ⟨hdD, hd1⟩ := Finset.mem_filter.1 hd
    rw [hDS, List.mem_toFinset] at hdD
    have : d = (v.1, f v) := Prod.ext hd1 hdf
    rw [← this]; exact hdD
  have hfU : ∀ v : {v // v ∈ U}, f v ∈ U := fun v =>
    hLU _ (hdL _ (hfd v)) _ (Sym2.mem_mk_right _ _)
  let g : {v // v ∈ U} → {v // v ∈ U} := fun v => ⟨f v, hfU v⟩
  have hg : Function.Injective g := fun a b h => hf (congrArg Subtype.val h)
  have hgs : Function.Surjective g := Finite.injective_iff_surjective.1 hg
  let H₁ : Finset (Sym2 V) := Finset.univ.image (fun v : {v // v ∈ U} => s(v.1, f v))
  have hH₁L : H₁ ⊆ L := by
    intro e he
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 he
    exact hdL _ (hfd v)
  have hdegH₁ : ∀ w ∈ U, deg H₁ w = 2 := by
    intro w hw
    obtain ⟨b, hb⟩ := hgs ⟨w, hw⟩
    have hfb : f b = w := congrArg Subtype.val hb
    have hne : s(w, f ⟨w, hw⟩) ≠ s(b.1, w) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · exact hdne _ (hfd ⟨w, hw⟩) h2.symm
      · -- the darts `(w, b)` and `(b, w)` give the same edge
        have h3 := hinj _ (hfd ⟨w, hw⟩) _ (hfd b) (by
          show s(w, f ⟨w, hw⟩) = s(b.1, f b); rw [h2, hfb, Sym2.eq_swap])
        simp only [Prod.mk.injEq] at h3
        exact hdne _ (hfd ⟨w, hw⟩) (show w = f ⟨w, hw⟩ by rw [h2]; exact h3.1)
    unfold deg
    rw [← Finset.card_pair hne]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hwe⟩
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 he
      rcases Sym2.mem_iff.1 hwe with h | h
      · left; subst h; rfl
      · right
        have : v = b := hg (Subtype.ext (by simp only [g]; rw [← h, hfb]))
        subst this; rw [h]
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_image.2 ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩, Sym2.mem_mk_left _ _⟩
      · refine ⟨Finset.mem_image.2 ⟨b, Finset.mem_univ _, by rw [hfb]⟩, Sym2.mem_mk_right _ _⟩
  refine ⟨H₁, L \ H₁, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hH₁L, fun w hw => ?_⟩
  refine ⟨hdegH₁ w hw, ?_⟩
  have := deg_union (Finset.disjoint_sdiff (s := H₁) (t := L)) w
  rw [Finset.union_sdiff_of_subset hH₁L, h4 w hw, hdegH₁ w hw] at this
  omega

end Petersen

/-! ## V Lemma 25 for `n` even (degree part of `EvR.even_2_15_full`) -/

section EvenSwitch

variable {V : Type*} [DecidableEq V]

open EvEnc in
theorem up_insert' (e : Sym2 V) (T : Finset (Sym2 V)) :
    up (insert e T) = insert (Sym2.map some e) (up T) := Finset.image_insert _ _ _

open EvEnc in
theorem up_singleton' (e : Sym2 V) : up {e} = {Sym2.map some e} := Finset.image_singleton _ _

open EvEnc in
theorem up_symmDiff' (L T : Finset (Sym2 V)) : up (symmDiff L T) = symmDiff (up L) (up T) := by
  ext x
  by_cases hn : none ∈ x
  · constructor
    · intro h
      exact absurd hn (none_not_mem_up h)
    · intro h
      rcases Finset.mem_symmDiff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd hn (none_not_mem_up h1)
      · exact absurd hn (none_not_mem_up h1)
  · obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem hn
    rw [mem_up, Finset.mem_symmDiff, Finset.mem_symmDiff, mem_up, mem_up]

variable [Fintype V] {F : Finset (Sym2 V)} {P : List (List V)}

open EvEnc in
/-- **V Lemma 25, `n` even** (degree part): the `(u, v)`-switch of an even packing. -/
theorem even_2_15 (hP : IsEvenPacking F P) {u v : V}
    (hdeg : deg (evenLeave F P) u + 2 ≤ deg (evenLeave F P) v) :
    ∃ (F' : Finset (Sym2 V)) (P' : List (List V)) (y z : V), IsEvenPacking F' P' ∧
      P'.map List.length = P.map List.length ∧ EvenEquivOn {x | x ≠ u ∧ x ≠ v} F P F' P' ∧
      s(v, y) ∈ evenLeave F P ∧ s(v, z) ∈ evenLeave F P ∧
      evenLeave F' P' = symmDiff (evenLeave F P) {s(u, y), s(v, y), s(u, z), s(v, z)} ∧
      deg (evenLeave F' P') u = deg (evenLeave F P) u + 2 ∧
      deg (evenLeave F' P') v + 2 = deg (evenLeave F P) v ∧
      (∀ x, x ≠ u → x ≠ v → deg (evenLeave F' P') x = deg (evenLeave F P) x) := by
  have hL := leave_enc hP
  obtain ⟨R, y', z', hR, hlen, heq, -, -, -, -, -, hvy, hvz, -, -, hL', hd1, hd2, hd3⟩ :=
    asym_2_15 (enc_packing hP) (u := some u) (v := some v)
      (by rw [hL, deg_up_some, deg_up_some]; exact hdeg)
  rw [hL] at hvy hvz hL' hd1 hd2 hd3
  rcases y' with _ | y
  · exact absurd (Sym2.mem_mk_right _ _) (none_not_mem_up hvy)
  rcases z' with _ | z
  · exact absurd (Sym2.mem_mk_right _ _) (none_not_mem_up hvz)
  have hS : (none : Option V) ∈ {x : Option V | x ≠ some u ∧ x ≠ some v} := by simp
  have hT : up {s(u, y), s(v, y), s(u, z), s(v, z)} =
      {s(some u, some y), s(some v, some y), s(some u, some z), s(some v, some z)} := by
    simp only [up_insert', up_singleton', map_some_mk]
  have hL'' : leave (completeEdges (Option V)) R =
      up (symmDiff (evenLeave F P) {s(u, y), s(v, y), s(u, z), s(v, z)}) := by
    rw [hL', up_symmDiff', hT]
  have hcov : ∀ a : V, s(none, some a) ∈ edgesOf (R ++ []) := by
    intro a
    rw [List.append_nil]
    by_contra h
    have : s(none, some a) ∈ leave (completeEdges (Option V)) R :=
      mem_leave.2 ⟨mem_completeEdges.2 (by simp), h⟩
    rw [hL''] at this
    exact none_not_mem_up this (Sym2.mem_mk_left _ _)
  obtain ⟨P', hF', hpack, hlen', hEq, hleave⟩ := decode (X := []) hP
    (by rw [List.append_nil]; exact hR) (by simp) hcov heq hS hlen
  simp only [List.map_nil, List.append_nil] at hpack hleave
  have hset : some ⁻¹' {x : Option V | x ≠ some u ∧ x ≠ some v} = {x | x ≠ u ∧ x ≠ v} := by
    ext x
    simp
  rw [hset] at hEq
  have hup : up (evenLeave (newF R) P') = leave (completeEdges (Option V)) R := by
    ext x
    constructor
    · intro h
      obtain ⟨e₀, he₀, rfl⟩ := mem_up_iff.1 h
      exact (hleave e₀).1 he₀
    · intro h
      have hn : none ∉ x := by
        rw [hL''] at h
        exact none_not_mem_up h
      obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem hn
      exact mem_up.2 ((hleave e₀).2 h)
  have hnew : evenLeave (newF R) P' =
      symmDiff (evenLeave F P) {s(u, y), s(v, y), s(u, z), s(v, z)} :=
    up_injective (hup.trans hL'')
  rw [← hup] at hd1 hd2 hd3
  refine ⟨newF R, P', y, z, ⟨hF', hpack⟩, hlen', hEq,
    (mem_up (e := s(v, y))).1 hvy, (mem_up (e := s(v, z))).1 hvz, hnew, ?_, ?_, ?_⟩
  · rw [← deg_up_some, ← deg_up_some (evenLeave F P)]
    exact hd1
  · rw [← deg_up_some, ← deg_up_some (evenLeave F P)]
    exact hd2
  · intro x hxu hxv
    rw [← deg_up_some, ← deg_up_some (evenLeave F P)]
    exact hd3 (some x) (fun h => hxu (Option.some_injective V h))
      (fun h => hxv (Option.some_injective V h))

open EvEnc in
/-- For `n` even every vertex has even degree in the leave of an even packing. -/
theorem evenLeave_even (hn : Even (Fintype.card V)) (hP : IsEvenPacking F P) (v : V) :
    Even (deg (evenLeave F P) v) := by
  have h := NL.leave_even (by rw [Fintype.card_option]; exact hn.add_one) (enc_packing hP)
    (some v)
  rwa [leave_enc hP, deg_up_some] at h

end EvenSwitch

/-! ## V Lemmas 41 and 25, repeated (`n` even) -/

section EvenLoops

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem evenLeave_card_eq {F F' : Finset (Sym2 V)} {P P' : List (List V)} (hP : IsEvenPacking F P)
    (hP' : IsEvenPacking F' P') {R : List ℕ}
    (hl : P'.map List.length = P.map List.length ++ R) :
    (evenLeave F' P').card + R.sum = (evenLeave F P).card := by
  have hc : ∀ {G : Finset (Sym2 V)}, IsOneFactor G → (completeEdges V \ G).card =
      (completeEdges V).card - Fintype.card V / 2 := by
    intro G hG
    rw [Finset.card_sdiff_of_subset (fun e he => mem_completeEdges.2 (hG.1 e he))]
    have := O4.card_oneFactor_mul_two hG
    congr 1; omega
  have h1 := hP.packing.sum_add_card_leave
  have h2 := hP'.packing.sum_add_card_leave
  rw [hc hP.oneFactor] at h1
  rw [hc hP'.oneFactor, hl, List.sum_append] at h2
  unfold evenLeave
  omega

/-- V Lemma 41 (`n` even), applied once per entry of `R`. -/
theorem even_grow_list (hn : Even (Fintype.card V)) (U : Finset V) (hU10 : 10 ≤ U.card) :
    ∀ (R : List ℕ) (F : Finset (Sym2 V)) (P : List (List V)), IsEvenPacking F P →
      (∀ e ∈ evenLeave F P, ∀ x ∈ e, x ∈ U) → (∀ m ∈ R, m = 3 ∨ m = 4 ∨ m = 5) →
      U.card + R.sum ≤ (evenLeave F P).card →
      ∃ F' P', IsEvenPacking F' P' ∧ P'.map List.length = P.map List.length ++ R ∧
        EvenEquivOn (↑U : Set V)ᶜ F P F' P' ∧ ∀ e ∈ evenLeave F' P', ∀ x ∈ e, x ∈ U
  | [], F, P, hP, hU, _, _ => ⟨F, P, hP, by simp, ⟨EquivOn.refl, fun _ _ _ _ _ => Iff.rfl⟩, hU⟩
  | m :: R, F, P, hP, hU, hR, hc => by
    have hm := hR m (List.mem_cons_self ..)
    rw [List.sum_cons] at hc
    obtain ⟨F1, P1, hP1, hl1, he1, hU1⟩ := EvNL.even_lemma41 hn U hU10 hP hU hm (by omega)
    have hc1 := evenLeave_card_eq hP hP1 hl1
    simp only [List.sum_cons, List.sum_nil] at hc1
    obtain ⟨F2, P2, hP2, hl2, he2, hU2⟩ := even_grow_list hn U hU10 R F1 P1 hP1 hU1
      (fun x hx => hR x (List.mem_cons_of_mem _ hx)) (by omega)
    refine ⟨F2, P2, hP2, by rw [hl2, hl1, List.append_assoc]; rfl,
      ⟨he1.1.trans he2.1, fun x hx y hy hxy => (he1.2 x hx y hy hxy).trans
        (he2.2 x hx y hy hxy)⟩, hU2⟩

/-- V Lemma 25 (`n` even), applied until every vertex of `U` has leave degree `d`. -/
theorem even_equalize (hn : Even (Fintype.card V)) (U : Finset V) (d : ℕ) (hd : Even d) :
    ∀ (N : ℕ) (F : Finset (Sym2 V)) (P : List (List V)), excess (evenLeave F P) U d ≤ N →
      IsEvenPacking F P → (∀ e ∈ evenLeave F P, ∀ x ∈ e, x ∈ U) →
      2 * (evenLeave F P).card = d * U.card →
      ∃ F' P', IsEvenPacking F' P' ∧ P'.map List.length = P.map List.length ∧
        EvenEquivOn (↑U : Set V)ᶜ F P F' P' ∧ (∀ e ∈ evenLeave F' P', ∀ x ∈ e, x ∈ U) ∧
        ∀ v ∈ U, deg (evenLeave F' P') v = d := by
  intro N
  induction N with
  | zero =>
    intro F P hN hP hU hc
    refine ⟨F, P, hP, rfl, ⟨EquivOn.refl, fun _ _ _ _ _ => Iff.rfl⟩, hU, ?_⟩
    by_contra hne
    push Not at hne
    have hsum : ∑ x ∈ U, deg (evenLeave F P) x = 2 * (evenLeave F P).card :=
      sum_deg_U (fun e he => mem_completeEdges.1 (Finset.mem_sdiff.1 (leave_subset he)).1) U hU
    obtain ⟨u, huU, v, hvU, hu, hv⟩ := exists_unequal U d hd (evenLeave_even hn hP)
      (by rw [hsum, hc]) hne
    have : deg (evenLeave F P) v - d ≤ excess (evenLeave F P) U d :=
      Finset.single_le_sum (f := fun x => deg (evenLeave F P) x - d)
        (fun _ _ => Nat.zero_le _) hvU
    omega
  | succ N ih =>
    intro F P hN hP hU hc
    by_cases hall : ∀ v ∈ U, deg (evenLeave F P) v = d
    · exact ⟨F, P, hP, rfl, ⟨EquivOn.refl, fun _ _ _ _ _ => Iff.rfl⟩, hU, hall⟩
    push Not at hall
    have hsum : ∑ x ∈ U, deg (evenLeave F P) x = 2 * (evenLeave F P).card :=
      sum_deg_U (fun e he => mem_completeEdges.1 (Finset.mem_sdiff.1 (leave_subset he)).1) U hU
    obtain ⟨u, huU, v, hvU, hu, hv⟩ := exists_unequal U d hd (evenLeave_even hn hP)
      (by rw [hsum, hc]) hall
    obtain ⟨F1, P1, y, z, hP1, hl1, he1, hvy, hvz, hL1, hd1, hd2, hd3⟩ :=
      even_2_15 hP (u := u) (v := v) (by omega)
    have hex := excess_lt huU hvU hu hv hd1 hd2 hd3
    have hyU : y ∈ U := hU _ hvy y (Sym2.mem_mk_right _ _)
    have hzU : z ∈ U := hU _ hvz z (Sym2.mem_mk_right _ _)
    have hU1 : ∀ e ∈ evenLeave F1 P1, ∀ x ∈ e, x ∈ U := by
      intro e he x hx
      rw [hL1] at he
      rcases Finset.mem_symmDiff.1 he with ⟨he, -⟩ | ⟨he, -⟩
      · exact hU e he x hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hx with rfl | rfl <;>
          first | exact huU | exact hvU | exact hyU | exact hzU
    have hc1 := evenLeave_card_eq hP hP1 (R := []) (by rw [hl1, List.append_nil])
    simp only [List.sum_nil, add_zero] at hc1
    obtain ⟨F2, P2, hP2, hl2, he2, hU2, hd⟩ := ih F1 P1 (by omega) hP1 hU1 (by rw [hc1]; exact hc)
    have hsub : (↑U : Set V)ᶜ ⊆ {x | x ≠ u ∧ x ≠ v} := by
      intro x hx
      simp only [Set.mem_compl_iff, Finset.mem_coe] at hx
      exact ⟨fun h => hx (h ▸ huU), fun h => hx (h ▸ hvU)⟩
    refine ⟨F2, P2, hP2, by rw [hl2, hl1], ⟨(he1.1.mono hsub).trans he2.1,
      fun x hx y hy hxy => (he1.2 x (hsub hx) y (hsub hy) hxy).trans (he2.2 x hx y hy hxy)⟩,
      hU2, hd⟩

end EvenLoops

/-! ## The vertex set `U ⊕ Fin 4` -/

section Even4

variable {U : Type} [Fintype U] [DecidableEq U]

/-- `U` inside `U ⊕ Fin 4`. -/
def inU4 (U : Type) [Fintype U] [DecidableEq U] : Finset (U ⊕ Fin 4) :=
  Finset.univ.image Sum.inl

theorem mem_inU4 {w : U ⊕ Fin 4} : w ∈ inU4 U ↔ w.isLeft := by
  rcases w with a | i <;> simp [inU4]

theorem card_inU4 : (inU4 U).card = Fintype.card U := by
  rw [inU4, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]

/-- The triangles through `∞†ᵢ` (`i = 0, 1`): `∞†ᵢ` and two vertices of `U`. -/
def tau4 (i : Fin 4) (c : List (U ⊕ Fin 4)) : Bool :=
  decide (Sum.inr i ∈ c ∧ (∀ j : Fin 4, j ≠ i → (Sum.inr j : U ⊕ Fin 4) ∉ c) ∧ c.length = 3)

theorem tau4_agree (i : Fin 4) {c c' : List (U ⊕ Fin 4)}
    (h : CycAgreeOn (↑(inU4 U) : Set _)ᶜ c c') : tau4 i c = tau4 i c' := by
  have hm : ∀ j : Fin 4, ((Sum.inr j : U ⊕ Fin 4) ∈ c ↔ (Sum.inr j : U ⊕ Fin 4) ∈ c') :=
    fun j => h.2.1 _ (by simp [mem_inU4])
  unfold tau4
  apply decide_eq_decide.2
  simp only [hm, h.1]

theorem tau4_meets (i : Fin 4) {c : List (U ⊕ Fin 4)} (h : tau4 i c = true) :
    ∃ x ∈ c, x ∈ (↑(inU4 U) : Set _)ᶜ := by
  unfold tau4 at h
  simp only [decide_eq_true_eq] at h
  exact ⟨Sum.inr i, h.1, by simp [mem_inU4]⟩

theorem tau4_shape (i : Fin 4) {c : List (U ⊕ Fin 4)} (h : tau4 i c = true) :
    Sum.inr i ∈ c ∧ c.length = 3 ∧ ∀ x ∈ c, x = Sum.inr i ∨ x ∈ inU4 U := by
  unfold tau4 at h
  simp only [decide_eq_true_eq] at h
  refine ⟨h.1, h.2.2, fun x hx => ?_⟩
  rcases x with a | j
  · exact Or.inr (by simp [mem_inU4])
  · by_cases hj : j = i
    · exact Or.inl (by rw [hj])
    · exact absurd hx (h.2.1 j hj)

theorem tau4_excl {c : List (U ⊕ Fin 4)} (h : tau4 1 c = true) : tau4 0 c = false := by
  unfold tau4 at h ⊢
  simp only [decide_eq_true_eq] at h
  exact decide_eq_false (fun h' => h.2.1 0 (by decide) h'.1)

theorem tau4_len {c : List (U ⊕ Fin 4)} (i : Fin 4) (h : c.length = 5) : tau4 i c = false := by
  unfold tau4
  exact decide_eq_false (fun h' => by omega)

end Even4

/-! ## Petersen's theorem, then V Lemma 20 twice -/

section TwoApex

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem leave_sdiff_of_sub {E H : Finset (Sym2 V)} {P : List (List V)} :
    leave (E \ H) P = leave E P \ H := by
  ext e
  simp only [mem_leave, Finset.mem_sdiff]
  tauto

/-- With a 4-regular leave on `U` and `u/2` triangles at each of two apexes outside `U`, the
triangles and the leave become `u` 5-cycles (V: Petersen's theorem, then Lemma 20 twice). -/
theorem two_apex (a b : V) (U : Finset V) (ha : a ∉ U) (hb : b ∉ U) {E : Finset (Sym2 V)}
    (hE : NoLoop E) {P : List (List V)} (hP : IsPacking E P)
    (hL : ∀ e ∈ leave E P, ∀ x ∈ e, x ∈ U) (h4 : ∀ v ∈ U, deg (leave E P) v = 4)
    (τ σ : List V → Bool)
    (hτ : ∀ c ∈ P, τ c = true → a ∈ c ∧ c.length = 3 ∧ ∀ x ∈ c, x = a ∨ x ∈ U)
    (hσ : ∀ c ∈ P, σ c = true → b ∈ c ∧ c.length = 3 ∧ ∀ x ∈ c, x = b ∨ x ∈ U)
    (hστ : ∀ c, σ c = true → τ c = false) (hσ5 : ∀ c : List V, c.length = 5 → σ c = false)
    (hcτ : 2 * P.countP τ = U.card) (hcσ : 2 * P.countP σ = U.card) :
    ∃ D D' : List (List V), D.map List.length = List.replicate (U.card / 2) 5 ∧
      D'.map List.length = List.replicate (U.card / 2) 5 ∧
      IsDecomp E (((P.filter (fun c => !τ c)).filter (fun c => !σ c)) ++ D ++ D') := by
  obtain ⟨H₁, H₂, hd, hu, hdeg⟩ := two_factor (leave E P)
    (fun e he => hE e (leave_subset he)) U hL h4
  have hH₂ : H₂ ⊆ leave E P := hu ▸ Finset.subset_union_right
  have hH₁ : H₁ ⊆ leave E P := hu ▸ Finset.subset_union_left
  -- first: apex `a` on `E \ H₂`
  have hP1 : IsPacking (E \ H₂) P := ⟨hP.isCycle, hP.nodup, fun e he => Finset.mem_sdiff.2
    ⟨hP.subset e he, fun h => (mem_leave.1 (hH₂ h)).2 he⟩⟩
  have hl1 : leave (E \ H₂) P = H₁ := by
    rw [leave_sdiff_of_sub, ← hu, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hd]
  obtain ⟨D, hDl, hDd⟩ := apex_convert a U ha (fun e he => hE e (Finset.mem_sdiff.1 he).1) hP1
    (by rw [hl1]; exact fun e he => hL e (hH₁ he)) (by rw [hl1]; exact fun v hv => (hdeg v hv).1)
    τ hτ hcτ
  -- second: apex `b` on `E`
  set P' := P.filter (fun c => !τ c) ++ D with hP'
  have hD5 : ∀ c ∈ D, c.length = 5 := fun c hc =>
    (List.eq_replicate_iff.1 hDl).2 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  have hP'E : IsPacking E P' := ⟨hDd.isCycle, hDd.nodup, fun e he =>
    (Finset.mem_sdiff.1 (hDd.subset e he)).1⟩
  have hl2 : leave E P' = H₂ := by
    ext e
    rw [mem_leave]
    constructor
    · rintro ⟨heE, hne⟩
      by_contra h2
      exact hne (hDd.cover e (Finset.mem_sdiff.2 ⟨heE, h2⟩))
    · intro h2
      refine ⟨leave_subset (hH₂ h2), fun he => ?_⟩
      exact (Finset.mem_sdiff.1 (hDd.subset e he)).2 h2
  have hcσ' : 2 * P'.countP σ = U.card := by
    rw [hP', List.countP_append, List.countP_filter]
    have h0 : D.countP σ = 0 := List.countP_eq_zero.2 (fun c hc => by rw [hσ5 c (hD5 c hc)]; simp)
    have h1 : P.countP (fun c => σ c && !τ c) = P.countP σ := by
      apply List.countP_congr
      intro c _
      cases h : σ c
      · simp
      · simp [hστ c h]
    rw [h0, h1, add_zero, hcσ]
  have hσ' : ∀ c ∈ P', σ c = true → b ∈ c ∧ c.length = 3 ∧ ∀ x ∈ c, x = b ∨ x ∈ U := by
    intro c hc h
    rcases List.mem_append.1 hc with hc | hc
    · exact hσ c (List.mem_filter.1 hc).1 h
    · rw [hσ5 c (hD5 c hc)] at h; exact absurd h (by simp)
  obtain ⟨D', hD'l, hD'd⟩ := apex_convert b U hb hE hP'E
    (by rw [hl2]; exact fun e he => hL e (hH₂ he)) (by rw [hl2]; exact fun v hv => (hdeg v hv).2)
    σ hσ' hcσ'
  have hDf : D.filter (fun c => !σ c) = D := by
    rw [List.filter_eq_self]
    intro c hc
    rw [hσ5 c (hD5 c hc)]; rfl
  refine ⟨D, D', hDl, hD'l, ?_⟩
  rw [hP', List.filter_append, hDf] at hD'd
  exact hD'd

end TwoApex

/-! ## The length bookkeeping of V Lemma 44 -/

theorem final_perm_even {a h : ℕ} {K R M F H : List ℕ} (hM : M.Perm (R ++ K))
    (hF : (List.replicate h 3 ++ List.replicate h 3 ++ F).Perm
      (H ++ K ++ List.replicate h 3 ++ List.replicate h 3 ++ List.replicate a 5 ++
        List.replicate a 5 ++ R)) :
    (F ++ List.replicate h 5 ++ List.replicate h 5).Perm
      (M ++ List.replicate a 5 ++ List.replicate a 5 ++ List.replicate h 5 ++
        List.replicate h 5 ++ H) := by
  rw [← Multiset.coe_eq_coe] at hM hF ⊢
  simp only [← Multiset.coe_add] at hM hF ⊢
  have hF' : (F : Multiset ℕ) = ↑H + ↑K + ↑(List.replicate a 5) + ↑(List.replicate a 5) + ↑R := by
    apply add_left_cancel (a := (↑(List.replicate h 3) + ↑(List.replicate h 3) : Multiset ℕ))
    rw [hF]; abel
  rw [hF', hM]; abel

/-! ## The start packing of V Lemma 44 -/

section EvenStart

variable {U : Type} [Fintype U] [DecidableEq U]

open NL (walkList isCycleList_walkList mem_walkList cycleEdges_walkList walkList_length)

local notation "B0" => (Sum.inr 0 : U ⊕ Fin 4)
local notation "B1" => (Sum.inr 1 : U ⊕ Fin 4)
local notation "B2" => (Sum.inr 2 : U ⊕ Fin 4)
local notation "B3" => (Sum.inr 3 : U ⊕ Fin 4)

/-- The edge map `U → U ⊕ Fin 4`. -/
abbrev ι4 : Sym2 U → Sym2 (U ⊕ Fin 4) := Sym2.map Sum.inl

/-- The complete-graph hom `U → U ⊕ Fin 4`. -/
def φ4 : (⊤ : SimpleGraph U) →g (⊤ : SimpleGraph (U ⊕ Fin 4)) where
  toFun := Sum.inl
  map_rel' := fun {a b} h => (top_adj _ _).2 (fun e => ((top_adj _ _).1 h) (Sum.inl_injective e))

@[simp] theorem coe_φ4 : ⇑(φ4 : (⊤ : SimpleGraph U) →g (⊤ : SimpleGraph (U ⊕ Fin 4))) = Sum.inl :=
  rfl

/-- The triangle `∞†ᵢ a b` over the edge `ab`. -/
noncomputable def tri4 (i : Fin 4) (f : Sym2 U) : List (U ⊕ Fin 4) :=
  [Sum.inr i, Sum.inl (Quot.out f).1, Sum.inl (Quot.out f).2]

theorem disj4 {F F' : Finset (Sym2 U)} {X X' : Finset (Sym2 (U ⊕ Fin 4))}
    (hF : Disjoint F F') (hX : Disjoint X X') (hA : ∀ e ∈ X, ∃ i, Sum.inr i ∈ e)
    (hA' : ∀ e ∈ X', ∃ i, Sum.inr i ∈ e) :
    Disjoint (F.image ι4 ∪ X) (F'.image ι4 ∪ X') := by
  have hι : ∀ f : Sym2 U, ∀ i : Fin 4, (Sum.inr i : U ⊕ Fin 4) ∉ ι4 f := by
    intro f i h
    obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 h
    exact Sum.inl_ne_inr ha
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases Finset.mem_union.1 h2 with h2 | h2
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨f', hf', hff⟩ := Finset.mem_image.1 h2
    rw [Sym2.map.injective Sum.inl_injective hff] at hf'
    exact Finset.disjoint_left.1 hF hf hf'
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨i, hi⟩ := hA' _ h2
    exact hι f i hi
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨i, hi⟩ := hA _ h1
    exact hι f i hi
  · exact Finset.disjoint_left.1 hX h1 h2

/-- The edges of `K_{U ⊕ Fin 4}` with an end outside `U`. -/
theorem cover4 {E : Finset (Sym2 (U ⊕ Fin 4))} {x y : U}
    (h01 : s(B1, B0) ∈ E) (h02 : s(B0, B2) ∈ E) (h03 : s(B3, B0) ∈ E) (h12 : s(B2, B1) ∈ E)
    (h13 : s(B3, B1) ∈ E) (h23 : s(B2, B3) ∈ E)
    (h0 : ∀ v : U, s(B0, Sum.inl v) ∈ E) (h1 : ∀ v : U, s(B1, Sum.inl v) ∈ E)
    (h2x : s(B2, Sum.inl x) ∈ E) (h2y : s(Sum.inl y, B2) ∈ E)
    (h3y : s(Sum.inl y, B3) ∈ E) (h3x : s(B3, Sum.inl x) ∈ E)
    (h2 : ∀ v : U, v ≠ x → v ≠ y → s(B2, Sum.inl v) ∈ E)
    (h3 : ∀ v : U, v ≠ x → v ≠ y → s(B3, Sum.inl v) ∈ E) :
    ∀ e : Sym2 (U ⊕ Fin 4), ¬ e.IsDiag → ∀ i : Fin 4, Sum.inr i ∈ e → e ∈ E := by
  intro e hd i hi
  rw [← Sym2.other_spec hi] at hd ⊢
  generalize Sym2.Mem.other hi = w at hd ⊢
  rw [Sym2.mk_isDiag_iff] at hd
  rcases w with v | j
  · fin_cases i
    · exact h0 v
    · exact h1 v
    · by_cases hvx : v = x
      · subst hvx; exact h2x
      by_cases hvy : v = y
      · subst hvy; rw [Sym2.eq_swap]; exact h2y
      exact h2 v hvx hvy
    · by_cases hvx : v = x
      · subst hvx; exact h3x
      by_cases hvy : v = y
      · subst hvy; rw [Sym2.eq_swap]; exact h3y
      exact h3 v hvx hvy
  · fin_cases i <;> fin_cases j <;> simp at hd
    all_goals first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 |
      (rw [Sym2.eq_swap]; first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 |
        exact h23)

/-- The triangles `∞†ᵢ a b` over a perfect matching `J` of `U` decompose `ι(J) ∪ star`. -/
theorem tri_decomp (i : Fin 4) (J : Finset (Sym2 U)) (hJ : IsOneFactor J) :
    IsDecomp (J.image ι4 ∪ star (Sum.inr i) (inU4 U)) (J.toList.map (tri4 i)) ∧
      (J.toList.map (tri4 i)).map List.length = List.replicate (Fintype.card U / 2) 3 := by
  have hJcard : J.card * 2 = Fintype.card U := O4.card_oneFactor_mul_two hJ
  have htri : ∀ f ∈ J, IsCycleList (tri4 i f) := by
    intro f hf
    have hd := hJ.1 f hf
    rw [← out_eq f, Sym2.mk_isDiag_iff] at hd
    refine ⟨?_, by simp [tri4]⟩
    simp [tri4, hd]
  have htriE : ∀ f : Sym2 U, cycleEdges (tri4 i f) =
      [s(Sum.inr i, Sum.inl (Quot.out f).1), s(Sum.inl (Quot.out f).1, Sum.inl (Quot.out f).2),
        s(Sum.inl (Quot.out f).2, Sum.inr i)] := by
    intro f; rfl
  have hlen : (J.toList.map (tri4 i)).map List.length = List.replicate J.card 3 := by
    refine List.eq_replicate_iff.2 ⟨by simp, fun l hl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
    rfl
  refine ⟨O4.isDecomp_of_cover ?_ ?_ ?_, by rw [hlen]; congr 1; omega⟩
  · intro c hc
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hc
    exact htri f (Finset.mem_toList.1 hf)
  · intro e he
    rw [mem_edgesOf]
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      refine ⟨tri4 i f, List.mem_map.2 ⟨f, Finset.mem_toList.2 hf, rfl⟩, ?_⟩
      rw [htriE]
      have : ι4 f = s(Sum.inl (Quot.out f).1, Sum.inl (Quot.out f).2) := by
        conv_lhs => rw [← out_eq f]
        rfl
      rw [this]; simp
    · obtain ⟨w, hw, rfl⟩ := mem_star.1 he
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨f, ⟨hf, hvf⟩, -⟩ := hJ.2 v
      refine ⟨tri4 i f, List.mem_map.2 ⟨f, Finset.mem_toList.2 hf, rfl⟩, ?_⟩
      rw [htriE]
      rw [← out_eq f] at hvf
      rcases Sym2.mem_iff.1 hvf with rfl | rfl
      · simp
      · simp [Sym2.eq_swap]
  · have hd : Disjoint (J.image ι4) (star (Sum.inr i) (inU4 U)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨w, -, hw⟩ := mem_star.1 h2
      have : (Sum.inr i : U ⊕ Fin 4) ∈ ι4 f := hw ▸ Sym2.mem_mk_left _ _
      obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 this
      exact Sum.inl_ne_inr ha
    rw [Finset.card_union_of_disjoint hd, card_star, card_inU4,
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective), hlen,
      List.sum_replicate, smul_eq_mul]
    omega

/-- A perfect matching of a Hamilton cycle of even length. -/
theorem matchP_oneFactor {c : List U} (hc : IsCycleList c) (hev : Even c.length)
    (hall : ∀ v, v ∈ c) {p : ℕ} (hp : p < 2) : IsOneFactor (matchP c p) := by
  refine ⟨fun f hf => not_isDiag_of_mem_cycleEdges hc (mem_cyc.1 (matchP_sub c p hf)),
    fun v => ?_⟩
  have h1 : deg (matchP c p) v = 1 := by rw [deg_matchP hc hev hp, if_pos (hall v)]
  obtain ⟨e, he⟩ := deg_eq_one_iff.1 h1
  have hm : e ∈ (matchP c p).filter (fun e => v ∈ e) := by rw [he]; exact Finset.mem_singleton_self e
  refine ⟨e, Finset.mem_filter.1 hm, fun f hf => ?_⟩
  have : f ∈ (matchP c p).filter (fun e => v ∈ e) := Finset.mem_filter.2 hf
  rw [he] at this
  exact Finset.mem_singleton.1 this

set_option maxHeartbeats 4000000 in
/-- **The start packing of V Lemma 44.** `|U| = u` even, `u ≥ 16`, `kk` empty or one length
`6 ≤ k ≤ u - 1`. Vertices `∞†₁ = inr 0`, `∞†₂ = inr 1`, `∞₁ = inr 2`, `∞₂ = inr 3`. There is an even
packing `{F} ∪ P` of `K_{U ⊕ Fin 4}` with lengths `(u + 4, 5, kk, 3^{u/2}, 3^{u/2}, 5^{(u-2)/2},
5^{(u-2)/2})` whose leave lies in `U`, with `u/2` triangles through each of `∞†₁` and `∞†₂`
(V: properties (i)-(iv)). -/
theorem even_start (hu : Even (Fintype.card U)) (h16 : 16 ≤ Fintype.card U) (kk : List ℕ)
    (hkk : kk = [] ∨ ∃ k, kk = [k] ∧ 6 ≤ k ∧ k ≤ Fintype.card U - 1) :
    ∃ (F : Finset (Sym2 (U ⊕ Fin 4))) (P : List (List (U ⊕ Fin 4))), IsEvenPacking F P ∧
      (∀ e ∈ evenLeave F P, ∀ x ∈ e, x ∈ inU4 U) ∧
      P.map List.length = [Fintype.card U + 4, 5] ++ kk ++
        List.replicate (Fintype.card U / 2) 3 ++ List.replicate (Fintype.card U / 2) 3 ++
        List.replicate ((Fintype.card U - 2) / 2) 5 ++
        List.replicate ((Fintype.card U - 2) / 2) 5 ∧
      P.countP (tau4 0) = Fintype.card U / 2 ∧ P.countP (tau4 1) = Fintype.card U / 2 := by
  classical
  set u := Fintype.card U with hudef
  obtain ⟨x⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  have hxy : x ≠ y := Ne.symm hyx
  let k : ℕ := kk.headD 6
  have hk6 : 6 ≤ k ∧ k ≤ u - 1 := by
    rcases hkk with rfl | ⟨k', rfl, h1, h2⟩
    · simp only [k, List.headD_nil]; omega
    · simp only [k, List.headD_cons]; omega
  obtain ⟨I, a, b, c, d, e, H, P, C, C₁, C₂, C₃, Q, hI1, hI2, hH, hHl, hP, hPl, hC, hCl,
    hC1, hC2, hC3, hv1, hv2, hv3, hQ, hQl, hdisj⟩ :=
    SD.startDecomp42.{0} U k x y hu h16 hk6.1 hk6.2 hxy
  simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, imp_false, not_false_eq_true,
    true_and] at hdisj
  obtain ⟨⟨dIH, dIP, dIC, dI1, dI2, dI3, dIQ, -⟩, ⟨dHP, dHC, dH1, dH2, dH3, dHQ, -⟩,
    ⟨dPC, dP1, dP2, dP3, dPQ, -⟩, ⟨dC1, dC2, dC3, dCQ, -⟩, ⟨d12, d13, d1Q, -⟩, ⟨d23, d2Q, -⟩,
    ⟨d3Q, -⟩, -⟩ := hdisj
  obtain ⟨c1l, cyc1, set1, len1⟩ := cyc_list_facts hxy hC1 hv1
  obtain ⟨c2l, cyc2, set2, len2⟩ := cyc_list_facts hxy hC2 hv2
  obtain ⟨c3l, cyc3, set3, len3⟩ := cyc_list_facts hxy hC3 hv3
  have hev3 : Even (walkList C₃).length := by
    rw [len3]; obtain ⟨r, hr⟩ := hu; exact ⟨r - 1, by omega⟩
  set m0 := matchP (walkList C₃) 0
  set m1 := matchP (walkList C₃) 1
  have hm0 : m0 ⊆ C₃.edges.toFinset := cyc3 ▸ matchP_sub _ 0
  have hm1 : m1 ⊆ C₃.edges.toFinset := cyc3 ▸ matchP_sub _ 1
  -- the `u`-cycle `B` and its two matchings `I†₁`, `I†₂`
  have hH1 : 1 ≤ H.length := by omega
  have bl := isCycleList_walkList hH
  have cycB : cyc (walkList H) = H.edges.toFinset := by
    unfold cyc; rw [cycleEdges_walkList H hH1]
  have hBall : ∀ v, v ∈ walkList H := by
    intro v
    have hl : (walkList H).toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup bl.1, walkList_length, hHl])
    rw [← List.mem_toFinset, hl]; exact Finset.mem_univ _
  have hevB : Even (walkList H).length := by rw [walkList_length, hHl]; exact hu
  set n0 := matchP (walkList H) 0
  set n1 := matchP (walkList H) 1
  have hn0 : n0 ⊆ H.edges.toFinset := cycB ▸ matchP_sub _ 0
  have hn1 : n1 ⊆ H.edges.toFinset := cycB ▸ matchP_sub _ 1
  have hn0F := matchP_oneFactor bl hevB hBall (p := 0) (by norm_num)
  have hn1F := matchP_oneFactor bl hevB hBall (p := 1) (by norm_num)
  -- the Hamilton cycle `P₁ ∪ [y, ∞₂, ∞†₂, ∞†₁, ∞₁, x]`
  let wH : (⊤ : SimpleGraph (U ⊕ Fin 4)).Walk (φ4 y) (φ4 x) :=
    Walk.cons (v := B3) (by simp) (Walk.cons (v := B1) (by simp) (Walk.cons (v := B0) (by simp)
      (Walk.cons (v := B2) (by simp) (Walk.cons (by simp) Walk.nil))))
  obtain ⟨qH, hqH⟩ : ∃ q, q = (P.map φ4).append wH := ⟨_, rfl⟩
  have hHam : walkList qH = P.support.map Sum.inl ++ [B3, B1, B0, B2] := by
    rw [hqH, walkList_append _ _ (by simp [wH]), Walk.support_map]
    simp [wH]
  have hHamE : cycleEdges (walkList qH) =
      P.edges.map ι4 ++ [s(Sum.inl y, B3), s(B3, B1), s(B1, B0), s(B0, B2), s(B2, Sum.inl x)] := by
    rw [cycleEdges_walkList qH (by rw [hqH, Walk.length_append]; simp [wH]), hqH,
      Walk.edges_append, Walk.edges_map]
    simp [wH]
  have hHamC : IsCycleList (walkList qH) := by
    rw [hHam]
    refine ⟨?_, by simp⟩
    rw [List.nodup_append]
    refine ⟨hP.support_nodup.map Sum.inl_injective, by simp, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    simp at hb
  -- the 5-cycle `P₂ ∪ [y, ∞₁, ∞₂, x]`
  let wP : (⊤ : SimpleGraph (U ⊕ Fin 4)).Walk (φ4 y) (φ4 x) :=
    Walk.cons (v := B2) (by simp) (Walk.cons (v := B3) (by simp) (Walk.cons (by simp) Walk.nil))
  obtain ⟨qP, hqP⟩ : ∃ q, q = (Q.map φ4).append wP := ⟨_, rfl⟩
  have hPen : walkList qP = Q.support.map Sum.inl ++ [B2, B3] := by
    rw [hqP, walkList_append _ _ (by simp [wP]), Walk.support_map]
    simp [wP]
  have hPenE : cycleEdges (walkList qP) =
      Q.edges.map ι4 ++ [s(Sum.inl y, B2), s(B2, B3), s(B3, Sum.inl x)] := by
    rw [cycleEdges_walkList qP (by rw [hqP, Walk.length_append]; simp [wP]), hqP,
      Walk.edges_append, Walk.edges_map]
    simp [wP]
  have hPenC : IsCycleList (walkList qP) := by
    rw [hPen]
    refine ⟨?_, by simp⟩
    rw [List.nodup_append]
    refine ⟨hQ.support_nodup.map Sum.inl_injective, by simp, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    simp at hb
  -- the `k`-cycle
  have hC1len : 1 ≤ C.length := by have := hC.three_le_length; omega
  let Kc : List (U ⊕ Fin 4) := (walkList C).map Sum.inl
  have hKcC : IsCycleList Kc := (isCycleList_walkList hC).map Sum.inl_injective
  have hKcE : cycleEdges Kc = C.edges.map ι4 := by
    simp only [Kc]; rw [cycleEdges_map, cycleEdges_walkList C hC1len]
  let Kl : List (List (U ⊕ Fin 4)) := kk.map (fun _ => Kc)
  let FK : Finset (Sym2 U) := if kk = [] then ∅ else C.edges.toFinset
  have hKl : IsDecomp (FK.image ι4) Kl := by
    rcases hkk with rfl | ⟨k', rfl, -, -⟩
    · simp [Kl, FK, isDecomp_nil]
    · have h := isDecomp_single hKcC
      have he : (cycleEdges Kc).toFinset = C.edges.toFinset.image ι4 := by
        rw [hKcE, toFinset_map']
      rw [he] at h
      simpa [Kl, FK] using h
  have hKlen : Kl.map List.length = kk := by
    rcases hkk with rfl | ⟨k', rfl, -, -⟩
    · rfl
    · simp only [Kl, Kc, List.map_cons, List.map_nil, List.length_map, walkList_length, hCl, k,
        List.headD_cons]
  -- the 1-factor `I + {∞₁∞†₂, ∞₂∞†₁}`
  have hIF : IsOneFactor I := ⟨fun f hf => SimpleGraph.not_isDiag_of_mem_edgeSet _ (hI1 f hf), hI2⟩
  -- the triangles through `∞†₁` and `∞†₂`
  obtain ⟨hT0, hT0len⟩ := tri_decomp 0 n0 hn0F
  obtain ⟨hT1, hT1len⟩ := tri_decomp 1 n1 hn1F
  set T0 := n0.toList.map (tri4 0)
  set T1 := n1.toList.map (tri4 1)
  -- `∞ᵢ ∨ (Cᵢ ∪ Iᵢ)` by V Lemma 20
  let S1 : Finset (U ⊕ Fin 4) := (Sxy x y).image Sum.inl
  have hS1 : ∀ w ∈ S1, ∃ v, w = Sum.inl v ∧ v ∈ walkList C₁ ∧ v ∈ walkList C₂ ∧
      v ∈ walkList C₃ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    refine ⟨v, rfl, ?_, ?_, ?_⟩
    · rw [← List.mem_toFinset, set1]; exact hv
    · rw [← List.mem_toFinset, set2]; exact hv
    · rw [← List.mem_toFinset, set3]; exact hv
  have hcardS1 : S1.card = u - 2 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, card_Sxy hxy]
  have hInS1 : ∀ {l : List U}, l.toFinset = Sxy x y → ∀ v, v ∈ l → Sum.inl v ∈ S1 := by
    intro l hl v hv
    exact Finset.mem_image.2 ⟨v, by rw [← hl]; exact List.mem_toFinset.2 hv, rfl⟩
  have five : ∀ (Ci : List U) (mi : Finset (Sym2 U)) (i : Fin 4),
      IsCycleList Ci → Ci.toFinset = Sxy x y → Disjoint (cyc Ci) mi → mi ⊆ cyc (walkList C₃) →
      (∀ v, deg mi v = if v ∈ walkList C₃ then 1 else 0) →
      ∃ D : List (List (U ⊕ Fin 4)), IsDecomp ((cyc Ci ∪ mi).image ι4 ∪ star (Sum.inr i) S1) D ∧
        D.map List.length = List.replicate ((u - 2) / 2) 5 := by
    intro Ci mi i hCi hset hd hsub hdeg
    have hiS : (Sum.inr i : U ⊕ Fin 4) ∉ S1 := by simp [S1]
    have hGS : ∀ e ∈ (cyc Ci ∪ mi).image ι4, ∀ w ∈ e, w ∈ S1 := by
      intro e he w hw
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.1 hw
      rcases Finset.mem_union.1 hf with hf | hf
      · exact hInS1 hset v (mem_of_mem_cycleEdges (mem_cyc.1 hf) hv)
      · exact hInS1 set3 v (mem_of_mem_cycleEdges (mem_cyc.1 (hsub hf)) hv)
    have hGl : NoLoop ((cyc Ci ∪ mi).image ι4) := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      rw [Sym2.isDiag_map Sum.inl_injective]
      rcases Finset.mem_union.1 hf with hf | hf
      · exact not_isDiag_of_mem_cycleEdges hCi (mem_cyc.1 hf)
      · exact not_isDiag_of_mem_cycleEdges c3l (mem_cyc.1 (hsub hf))
    obtain ⟨D, hD, hD5⟩ := c5_fin (Sum.inr i) S1 hiS ((cyc Ci ∪ mi).image ι4) (mi.image ι4)
      hGS hGl
      (by
        intro w hw
        obtain ⟨v, rfl, -, -, hv3⟩ := hS1 w hw
        have hvC : v ∈ Ci := by rw [← List.mem_toFinset, hset, ← set3]; exact List.mem_toFinset.2 hv3
        rw [deg_image Sum.inl_injective, deg_union hd, deg_cyc hCi, if_pos hvC, hdeg, if_pos hv3])
      (Finset.image_subset_image Finset.subset_union_right)
      (by
        intro w hw
        obtain ⟨v, rfl, -, -, hv3⟩ := hS1 w hw
        rw [deg_image Sum.inl_injective, hdeg, if_pos hv3])
    refine ⟨D, hD, ?_⟩
    have hall : D.map List.length = List.replicate D.length 5 :=
      List.eq_replicate_iff.2 ⟨by simp, fun l hl => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl; exact hD5 c hc⟩
    have hs := hD.sum_length
    rw [hall, List.sum_replicate, smul_eq_mul] at hs
    have hdisjS : Disjoint ((cyc Ci ∪ mi).image ι4) (star (Sum.inr i) S1) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨w, hw, rfl⟩ := mem_star.1 h2
      exact hiS (hGS _ h1 _ (Sym2.mem_mk_left _ _))
    have hcm : 2 * mi.card = u - 2 := by
      have := sum_deg mi (fun e he => not_isDiag_of_mem_cycleEdges c3l (mem_cyc.1 (hsub he)))
      rw [Finset.sum_congr rfl (fun v _ => hdeg v), Finset.sum_boole] at this
      rw [← this, ← len3]
      have : (Finset.univ.filter (fun v => v ∈ walkList C₃)) = (walkList C₃).toFinset := by
        ext v; simp
      rw [this, List.toFinset_card_of_nodup c3l.1]
      simp
    have hcc : (cyc Ci).card = u - 2 := by
      rw [card_cyc hCi, ← List.toFinset_card_of_nodup hCi.1, hset, card_Sxy hxy]
    rw [Finset.card_union_of_disjoint hdisjS, card_star, hcardS1,
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Finset.card_union_of_disjoint hd, hcc] at hs
    rw [hall]
    congr 1
    obtain ⟨r, hr⟩ := hu
    omega
  have hd1 : Disjoint (cyc (walkList C₁)) m0 := by
    rw [cyc1]; exact Finset.disjoint_of_subset_right hm0 d13
  have hd2 : Disjoint (cyc (walkList C₂)) m1 := by
    rw [cyc2]; exact Finset.disjoint_of_subset_right hm1 d23
  obtain ⟨D1, hD1, hD1len⟩ := five (walkList C₁) m0 2 c1l set1 hd1
    (matchP_sub _ 0) (deg_matchP c3l hev3 (by norm_num))
  obtain ⟨D2, hD2, hD2len⟩ := five (walkList C₂) m1 3 c2l set2 hd2
    (matchP_sub _ 1) (deg_matchP c3l hev3 (by norm_num))
  -- the pieces and their edge sets
  have hHamD := isDecomp_single hHamC
  have hPenD := isDecomp_single hPenC
  obtain ⟨XH, hXH⟩ : ∃ X : Finset (Sym2 (U ⊕ Fin 4)),
      X = {s(Sum.inl y, B3), s(B3, B1), s(B1, B0), s(B0, B2), s(B2, Sum.inl x)} := ⟨_, rfl⟩
  obtain ⟨XP, hXP⟩ : ∃ X : Finset (Sym2 (U ⊕ Fin 4)),
      X = {s(Sum.inl y, B2), s(B2, B3), s(B3, Sum.inl x)} := ⟨_, rfl⟩
  obtain ⟨XF, hXF⟩ : ∃ X : Finset (Sym2 (U ⊕ Fin 4)), X = {s(B2, B1), s(B3, B0)} := ⟨_, rfl⟩
  have eHam : (cycleEdges (walkList qH)).toFinset = P.edges.toFinset.image ι4 ∪ XH := by
    rw [hHamE, List.toFinset_append, toFinset_map', hXH]; simp
  have ePen : (cycleEdges (walkList qP)).toFinset = Q.edges.toFinset.image ι4 ∪ XP := by
    rw [hPenE, List.toFinset_append, toFinset_map', hXP]; simp
  rw [eHam] at hHamD
  rw [ePen] at hPenD
  have eK : FK.image ι4 = FK.image ι4 ∪ (∅ : Finset (Sym2 (U ⊕ Fin 4))) := by simp
  rw [eK] at hKl
  have eD1 : (cyc (walkList C₁) ∪ m0).image ι4 ∪ star B2 S1 =
      (C₁.edges.toFinset ∪ m0).image ι4 ∪ star B2 S1 := by rw [cyc1]
  have eD2 : (cyc (walkList C₂) ∪ m1).image ι4 ∪ star B3 S1 =
      (C₂.edges.toFinset ∪ m1).image ι4 ∪ star B3 S1 := by rw [cyc2]
  rw [eD1] at hD1
  rw [eD2] at hD2
  -- the A-parts carry an `inr` vertex
  have aH : ∀ e ∈ XH, ∃ i, (Sum.inr i : U ⊕ Fin 4) ∈ e := by
    intro e he; rw [hXH] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨_, Sym2.mem_mk_right _ _⟩ |
      exact ⟨_, Sym2.mem_mk_left _ _⟩
  have aP : ∀ e ∈ XP, ∃ i, (Sum.inr i : U ⊕ Fin 4) ∈ e := by
    intro e he; rw [hXP] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> first | exact ⟨_, Sym2.mem_mk_right _ _⟩ |
      exact ⟨_, Sym2.mem_mk_left _ _⟩
  have aF : ∀ e ∈ XF, ∃ i, (Sum.inr i : U ⊕ Fin 4) ∈ e := by
    intro e he; rw [hXF] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact ⟨_, Sym2.mem_mk_left _ _⟩
  have aK : ∀ e ∈ (∅ : Finset (Sym2 (U ⊕ Fin 4))), ∃ i, (Sum.inr i : U ⊕ Fin 4) ∈ e := by simp
  have aS : ∀ (i : Fin 4) (S : Finset (U ⊕ Fin 4)), ∀ e ∈ star (Sum.inr i) S,
      ∃ j, (Sum.inr j : U ⊕ Fin 4) ∈ e := by
    intro i S e he
    obtain ⟨w, -, rfl⟩ := mem_star.1 he
    exact ⟨i, Sym2.mem_mk_left _ _⟩
  have lS1 : ∀ w ∈ S1, w.isLeft := by
    intro w hw; obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw; rfl
  have lU : ∀ w ∈ inU4 U, w.isLeft := fun w hw => mem_inU4.1 hw
  -- an A-part edge set against a star
  have xs : ∀ (X : Finset (Sym2 (U ⊕ Fin 4))) (i : Fin 4) (S : Finset (U ⊕ Fin 4)),
      (∀ e ∈ X, ∀ w, s(Sum.inr i, w) = e → w ∈ S → False) →
        Disjoint X (star (Sum.inr i) S) := by
    intro X i S h
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨w, hw, rfl⟩ := mem_star.1 h2
    exact h _ h1 w rfl hw
  -- U-part disjointness from Lemma 42
  have dFK : ∀ F : Finset (Sym2 U), Disjoint F C.edges.toFinset → Disjoint F FK := by
    intro F h; simp only [FK]; split_ifs
    · exact Finset.disjoint_empty_right _
    · exact h
  have dFK' : ∀ F : Finset (Sym2 U), Disjoint C.edges.toFinset F → Disjoint FK F := by
    intro F h; exact (dFK F h.symm).symm
  have d01 : Disjoint m0 m1 := matchP_disjoint c3l
  have e01 : Disjoint n0 n1 := matchP_disjoint bl
  have u1 : ∀ F, Disjoint F C₁.edges.toFinset → Disjoint F C₃.edges.toFinset →
      Disjoint F (C₁.edges.toFinset ∪ m0) := fun F h1 h3 =>
    Finset.disjoint_union_right.2 ⟨h1, Finset.disjoint_of_subset_right hm0 h3⟩
  have u2 : ∀ F, Disjoint F C₂.edges.toFinset → Disjoint F C₃.edges.toFinset →
      Disjoint F (C₂.edges.toFinset ∪ m1) := fun F h1 h3 =>
    Finset.disjoint_union_right.2 ⟨h1, Finset.disjoint_of_subset_right hm1 h3⟩
  have v0 : ∀ F, Disjoint H.edges.toFinset F → Disjoint n0 F := fun F h =>
    Finset.disjoint_of_subset_left hn0 h
  have v1 : ∀ F, Disjoint H.edges.toFinset F → Disjoint n1 F := fun F h =>
    Finset.disjoint_of_subset_left hn1 h
  -- the A-parts against the stars
  have sU : ∀ (X : Finset (Sym2 (U ⊕ Fin 4))) (i : Fin 4),
      (∀ e ∈ X, ∀ v : U, s(Sum.inr i, Sum.inl v) ≠ e) → Disjoint X (star (Sum.inr i) (inU4 U)) := by
    intro X i h
    refine xs X i _ (fun e he w hw hwS => ?_)
    rcases w with v | j
    · exact h e he v hw
    · simp [mem_inU4] at hwS
  have sS : ∀ (X : Finset (Sym2 (U ⊕ Fin 4))) (i : Fin 4),
      (∀ e ∈ X, ∀ v : U, v ≠ x → v ≠ y → s(Sum.inr i, Sum.inl v) ≠ e) →
        Disjoint X (star (Sum.inr i) S1) := by
    intro X i h
    refine xs X i _ (fun e he w hw hwS => ?_)
    rcases w with v | j
    · have hv : v ≠ x ∧ v ≠ y := by simpa [S1, Sxy] using hwS
      exact h e he v hv.1 hv.2 hw
    · simp [S1] at hwS
  have sH0 : Disjoint XH (star B0 (inU4 U)) := sU XH 0 (by
    intro e he v h; rw [hXH] at he; subst h; simp [Sym2.eq_iff] at he)
  have sH1 : Disjoint XH (star B1 (inU4 U)) := sU XH 1 (by
    intro e he v h; rw [hXH] at he; subst h; simp [Sym2.eq_iff] at he)
  have sH2 : Disjoint XH (star B2 S1) := sS XH 2 (by
    intro e he v hx hy h; rw [hXH] at he; subst h; simp [Sym2.eq_iff, hx, hy] at he)
  have sH3 : Disjoint XH (star B3 S1) := sS XH 3 (by
    intro e he v hx hy h; rw [hXH] at he; subst h; simp [Sym2.eq_iff, hx, hy] at he)
  have sP0 : Disjoint XP (star B0 (inU4 U)) := sU XP 0 (by
    intro e he v h; rw [hXP] at he; subst h; simp [Sym2.eq_iff] at he)
  have sP1 : Disjoint XP (star B1 (inU4 U)) := sU XP 1 (by
    intro e he v h; rw [hXP] at he; subst h; simp [Sym2.eq_iff] at he)
  have sP2 : Disjoint XP (star B2 S1) := sS XP 2 (by
    intro e he v hx hy h; rw [hXP] at he; subst h; simp [Sym2.eq_iff, hx, hy] at he)
  have sP3 : Disjoint XP (star B3 S1) := sS XP 3 (by
    intro e he v hx hy h; rw [hXP] at he; subst h; simp [Sym2.eq_iff, hx, hy] at he)
  have sF0 : Disjoint XF (star B0 (inU4 U)) := sU XF 0 (by
    intro e he v h; rw [hXF] at he; subst h; simp [Sym2.eq_iff] at he)
  have sF1 : Disjoint XF (star B1 (inU4 U)) := sU XF 1 (by
    intro e he v h; rw [hXF] at he; subst h; simp [Sym2.eq_iff] at he)
  have sF2 : Disjoint XF (star B2 S1) := sS XF 2 (by
    intro e he v hx hy h; rw [hXF] at he; subst h; simp [Sym2.eq_iff] at he)
  have sF3 : Disjoint XF (star B3 S1) := sS XF 3 (by
    intro e he v hx hy h; rw [hXF] at he; subst h; simp [Sym2.eq_iff] at he)
  have sHP : Disjoint XH XP := by
    rw [hXH, hXP, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff] at h2 <;> simp_all
  have sFH : Disjoint XF XH := by
    rw [hXF, hXH, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> simp [Sym2.eq_iff] at h2
  have sFP : Disjoint XF XP := by
    rw [hXF, hXP, Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> simp [Sym2.eq_iff] at h2
  have ss : ∀ (i j : Fin 4), i ≠ j → ∀ (S S' : Finset (U ⊕ Fin 4)), (∀ w ∈ S', w.isLeft) →
      Disjoint (star (Sum.inr i) S) (star (Sum.inr j) S') := by
    intro i j hij S S' hS'
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨w, -, rfl⟩ := mem_star.1 h1
    obtain ⟨w', hw', h⟩ := mem_star.1 h2
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact hij (Sum.inr_injective h).symm
    · have := hS' w' hw'; rw [h] at this; simp at this
  -- the start packing
  let EH := P.edges.toFinset.image ι4 ∪ XH
  let EP := Q.edges.toFinset.image ι4 ∪ XP
  let EK := FK.image ι4 ∪ (∅ : Finset (Sym2 (U ⊕ Fin 4)))
  let ET0 := n0.image ι4 ∪ star B0 (inU4 U)
  let ET1 := n1.image ι4 ∪ star B1 (inU4 U)
  let E1 := (C₁.edges.toFinset ∪ m0).image ι4 ∪ star B2 S1
  let E2 := (C₂.edges.toFinset ∪ m1).image ι4 ∪ star B3 S1
  let EF := I.image ι4 ∪ XF
  have d12' : Disjoint E1 E2 :=
    disj4 (Finset.disjoint_union_left.2 ⟨u2 _ d12 d13, Finset.disjoint_union_right.2
      ⟨Finset.disjoint_of_subset_left hm0 d23.symm, d01⟩⟩) (ss 2 3 (by decide) _ _ lS1)
      (aS 2 S1) (aS 3 S1)
  have dT01 : Disjoint ET0 ET1 := disj4 e01 (ss 0 1 (by decide) _ _ lU) (aS 0 _) (aS 1 _)
  have dT01' : Disjoint ET0 E1 := disj4 (v0 _ (u1 _ dH1 dH3)) (ss 0 2 (by decide) _ _ lS1)
    (aS 0 _) (aS 2 S1)
  have dT02 : Disjoint ET0 E2 := disj4 (v0 _ (u2 _ dH2 dH3)) (ss 0 3 (by decide) _ _ lS1)
    (aS 0 _) (aS 3 S1)
  have dT11 : Disjoint ET1 E1 := disj4 (v1 _ (u1 _ dH1 dH3)) (ss 1 2 (by decide) _ _ lS1)
    (aS 1 _) (aS 2 S1)
  have dT12 : Disjoint ET1 E2 := disj4 (v1 _ (u2 _ dH2 dH3)) (ss 1 3 (by decide) _ _ lS1)
    (aS 1 _) (aS 3 S1)
  have dKT0 : Disjoint EK ET0 := disj4 (dFK' _ (v0 _ dHC).symm) (by simp) aK (aS 0 _)
  have dKT1 : Disjoint EK ET1 := disj4 (dFK' _ (v1 _ dHC).symm) (by simp) aK (aS 1 _)
  have dK1 : Disjoint EK E1 := disj4 (dFK' _ (u1 _ dC1 dC3)) (by simp) aK (aS 2 S1)
  have dK2 : Disjoint EK E2 := disj4 (dFK' _ (u2 _ dC2 dC3)) (by simp) aK (aS 3 S1)
  have dPK : Disjoint EP EK := disj4 (dFK _ dCQ.symm) (by simp) aP aK
  have dPT0 : Disjoint EP ET0 := disj4 (v0 _ dHQ).symm sP0 aP (aS 0 _)
  have dPT1 : Disjoint EP ET1 := disj4 (v1 _ dHQ).symm sP1 aP (aS 1 _)
  have dP1' : Disjoint EP E1 := disj4 (u1 _ d1Q.symm d3Q.symm) sP2 aP (aS 2 S1)
  have dP2' : Disjoint EP E2 := disj4 (u2 _ d2Q.symm d3Q.symm) sP3 aP (aS 3 S1)
  have dHP' : Disjoint EH EP := disj4 dPQ sHP aH aP
  have dHK : Disjoint EH EK := disj4 (dFK _ dPC) (by simp) aH aK
  have dHT0 : Disjoint EH ET0 := disj4 (v0 _ dHP).symm sH0 aH (aS 0 _)
  have dHT1 : Disjoint EH ET1 := disj4 (v1 _ dHP).symm sH1 aH (aS 1 _)
  have dH1' : Disjoint EH E1 := disj4 (u1 _ dP1 dP3) sH2 aH (aS 2 S1)
  have dH2' : Disjoint EH E2 := disj4 (u2 _ dP2 dP3) sH3 aH (aS 3 S1)
  -- the 1-factor against the pieces
  have dFH : Disjoint EF EH := disj4 dIP sFH aF aH
  have dFP : Disjoint EF EP := disj4 dIQ sFP aF aP
  have dFK2 : Disjoint EF EK := disj4 (dFK _ dIC) (by simp) aF aK
  have dFT0 : Disjoint EF ET0 := disj4 (v0 _ dIH.symm).symm sF0 aF (aS 0 _)
  have dFT1 : Disjoint EF ET1 := disj4 (v1 _ dIH.symm).symm sF1 aF (aS 1 _)
  have dF1 : Disjoint EF E1 := disj4 (u1 _ dI1 dI3) sF2 aF (aS 2 S1)
  have dF2 : Disjoint EF E2 := disj4 (u2 _ dI2 dI3) sF3 aF (aS 3 S1)
  let P0 := [walkList qH] ++ ([walkList qP] ++ (Kl ++ (T0 ++ (T1 ++ (D1 ++ D2)))))
  set ALL := EH ∪ (EP ∪ (EK ∪ (ET0 ∪ (ET1 ∪ (E1 ∪ E2))))) with hALL
  have hdec : IsDecomp ALL P0 :=
    hHamD.append (hPenD.append (hKl.append (hT0.append (hT1.append (hD1.append hD2 d12')
      (Finset.disjoint_union_right.2 ⟨dT11, dT12⟩))
      (Finset.disjoint_union_right.2 ⟨dT01, Finset.disjoint_union_right.2 ⟨dT01', dT02⟩⟩))
      (Finset.disjoint_union_right.2 ⟨dKT0, Finset.disjoint_union_right.2 ⟨dKT1,
        Finset.disjoint_union_right.2 ⟨dK1, dK2⟩⟩⟩))
      (Finset.disjoint_union_right.2 ⟨dPK, Finset.disjoint_union_right.2 ⟨dPT0,
        Finset.disjoint_union_right.2 ⟨dPT1, Finset.disjoint_union_right.2 ⟨dP1', dP2'⟩⟩⟩⟩))
      (Finset.disjoint_union_right.2 ⟨dHP', Finset.disjoint_union_right.2 ⟨dHK,
        Finset.disjoint_union_right.2 ⟨dHT0, Finset.disjoint_union_right.2 ⟨dHT1,
          Finset.disjoint_union_right.2 ⟨dH1', dH2'⟩⟩⟩⟩⟩)
  have dFA : Disjoint EF ALL := Finset.disjoint_union_right.2 ⟨dFH, Finset.disjoint_union_right.2
    ⟨dFP, Finset.disjoint_union_right.2 ⟨dFK2, Finset.disjoint_union_right.2 ⟨dFT0,
      Finset.disjoint_union_right.2 ⟨dFT1, Finset.disjoint_union_right.2 ⟨dF1, dF2⟩⟩⟩⟩⟩⟩
  -- `EF` is a 1-factor
  have hEF : IsOneFactor EF := by
    refine ⟨fun e he => ?_, fun w => ?_⟩
    · rcases Finset.mem_union.1 he with he | he
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
        rw [Sym2.isDiag_map Sum.inl_injective]; exact hIF.1 f hf
      · rw [hXF] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp
    · have hX : ∀ f : Sym2 U, ∀ i : Fin 4, (Sum.inr i : U ⊕ Fin 4) ∉ ι4 f := by
        intro f i h
        obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 h
        exact Sum.inl_ne_inr ha
      rcases w with v | i
      · obtain ⟨f, ⟨hf, hvf⟩, hu⟩ := hI2 v
        refine ⟨ι4 f, ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf),
          Sym2.mem_map.2 ⟨v, hvf, rfl⟩⟩, ?_⟩
        rintro e ⟨he, hve⟩
        rcases Finset.mem_union.1 he with he | he
        · obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 he
          obtain ⟨v', hv', hvv⟩ := Sym2.mem_map.1 hve
          rw [Sum.inl_injective hvv] at hv'
          rw [hu f' ⟨hf', hv'⟩]
        · rw [hXF] at he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp at hve
      · have hmem : ∀ e, (e ∈ EF ∧ Sum.inr i ∈ e) ↔ (e ∈ XF ∧ Sum.inr i ∈ e) := by
          intro e
          constructor
          · rintro ⟨he, hie⟩
            rcases Finset.mem_union.1 he with he | he
            · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 he
              exact absurd hie (hX f i)
            · exact ⟨he, hie⟩
          · rintro ⟨he, hie⟩
            exact ⟨Finset.mem_union_right _ he, hie⟩
        simp only [hmem, hXF, Finset.mem_insert, Finset.mem_singleton]
        fin_cases i
        · exact ⟨s(B3, B0), by simp, by rintro e ⟨rfl | rfl, h⟩ <;> simp at h ⊢⟩
        · exact ⟨s(B2, B1), by simp, by rintro e ⟨rfl | rfl, h⟩ <;> simp at h ⊢⟩
        · exact ⟨s(B2, B1), by simp, by rintro e ⟨rfl | rfl, h⟩ <;> simp at h ⊢⟩
        · exact ⟨s(B3, B0), by simp, by rintro e ⟨rfl | rfl, h⟩ <;> simp at h ⊢⟩
  -- the cover of the edges at `∞†₁, ∞†₂, ∞₁, ∞₂`
  have hcov : ∀ e : Sym2 (U ⊕ Fin 4), ¬ e.IsDiag → ∀ i : Fin 4, Sum.inr i ∈ e →
      e ∈ EF ∪ ALL := by
    have mH : ∀ f ∈ XH, f ∈ EF ∪ ALL := fun f hf =>
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hf))
    have mP : ∀ f ∈ XP, f ∈ EF ∪ ALL := fun f hf =>
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hf)))
    have mF : ∀ f ∈ XF, f ∈ EF ∪ ALL := fun f hf =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hf)
    have mT0 : ∀ v : U, s(B0, Sum.inl v) ∈ EF ∪ ALL := fun v =>
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_star.2 ⟨Sum.inl v, by simp [mem_inU4], rfl⟩))))))
    have mT1 : ∀ v : U, s(B1, Sum.inl v) ∈ EF ∪ ALL := fun v =>
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_star.2 ⟨Sum.inl v, by simp [mem_inU4], rfl⟩)))))))
    have m2 : ∀ v : U, v ≠ x → v ≠ y → s(B2, Sum.inl v) ∈ EF ∪ ALL := fun v hx hy =>
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_star.2 ⟨Sum.inl v, by simp [S1, Sxy, hx, hy], rfl⟩))))))))
    have m3 : ∀ v : U, v ≠ x → v ≠ y → s(B3, Sum.inl v) ∈ EF ∪ ALL := fun v hx hy =>
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_union_right _
            (mem_star.2 ⟨Sum.inl v, by simp [S1, Sxy, hx, hy], rfl⟩))))))))
    exact cover4 (mH _ (by rw [hXH]; simp)) (mH _ (by rw [hXH]; simp)) (mF _ (by rw [hXF]; simp))
      (mF _ (by rw [hXF]; simp)) (mH _ (by rw [hXH]; simp)) (mP _ (by rw [hXP]; simp)) mT0 mT1
      (mH _ (by rw [hXH]; simp)) (mP _ (by rw [hXP]; simp)) (mH _ (by rw [hXH]; simp))
      (mP _ (by rw [hXP]; simp)) m2 m3
  refine ⟨EF, P0, ⟨hEF, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- a packing of `K_{U ⊕ Fin 4} - EF`
    refine ⟨hdec.isCycle, hdec.nodup, fun e he => ?_⟩
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
    refine Finset.mem_sdiff.2 ⟨mem_completeEdges.2 (not_isDiag_of_mem_cycleEdges
      (hdec.isCycle c hc) hec), fun hF => Finset.disjoint_left.1 dFA hF (hdec.subset e he)⟩
  · -- every edge at `∞†₁, ∞†₂, ∞₁, ∞₂` is used
    intro e he w hw
    rw [mem_evenLeave] at he
    rcases w with v | i
    · simp [mem_inU4]
    · exfalso
      rcases Finset.mem_union.1 (hcov e he.1 i hw) with h | h
      · exact he.2.1 h
      · exact he.2.2 (hdec.cover e h)
  · -- the lengths
    simp only [P0, List.map_append, List.map_cons, List.map_nil, hKlen, hT0len, hT1len, hD1len,
      hD2len, hHam, hPen, List.length_append, List.length_map, Walk.length_support, hPl, hQl,
      List.length_cons, List.length_nil]
    have : u - 1 + 1 + 4 = u + 4 := by omega
    rw [this]
    simp
    rw [← List.append_assoc, ← List.replicate_add]
  · -- the triangles through `∞†₁`
    have h1 : tau4 0 (walkList qH) = false := by
      unfold tau4; exact decide_eq_false (fun h => by
        have := h.2.2; rw [hHam] at this; simp at this)
    have h2 : tau4 0 (walkList qP) = false :=
      tau4_len 0 (by rw [hPen]; simp [hQl])
    have hK : Kl.countP (tau4 0) = 0 := by
      rw [List.countP_eq_zero]
      intro c hc
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
      simp [tau4, Kc]
    have hT : T0.countP (tau4 0) = T0.length := by
      rw [List.countP_eq_length]
      intro c hc
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
      simp [tau4, tri4]
    have hT' : T1.countP (tau4 0) = 0 := by
      rw [List.countP_eq_zero]
      intro c hc
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
      simp [tau4, tri4]
    have h5 : ∀ D : List (List (U ⊕ Fin 4)), (∀ c ∈ D, c.length = 5) →
        D.countP (tau4 0) = 0 := by
      intro D hD
      rw [List.countP_eq_zero]
      intro c hc
      simp [tau4_len 0 (hD c hc)]
    have hD1' : ∀ c ∈ D1, c.length = 5 := fun c hc =>
      (List.eq_replicate_iff.1 hD1len).2 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    have hD2' : ∀ c ∈ D2, c.length = 5 := fun c hc =>
      (List.eq_replicate_iff.1 hD2len).2 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    have hTl : T0.length = u / 2 := by
      have := congrArg List.length hT0len
      simpa using this
    simp only [P0, List.countP_append, List.countP_cons, List.countP_nil, h1, h2, hK, hT, hT',
      h5 D1 hD1', h5 D2 hD2', hTl]
    simp
  · -- the triangles through `∞†₂`
    have h1 : tau4 1 (walkList qH) = false := by
      unfold tau4; exact decide_eq_false (fun h => by
        have := h.2.2; rw [hHam] at this; simp at this)
    have h2 : tau4 1 (walkList qP) = false :=
      tau4_len 1 (by rw [hPen]; simp [hQl])
    have hK : Kl.countP (tau4 1) = 0 := by
      rw [List.countP_eq_zero]
      intro c hc
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
      simp [tau4, Kc]
    have hT : T1.countP (tau4 1) = T1.length := by
      rw [List.countP_eq_length]
      intro c hc
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
      simp [tau4, tri4]
    have hT' : T0.countP (tau4 1) = 0 := by
      rw [List.countP_eq_zero]
      intro c hc
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
      simp [tau4, tri4]
    have h5 : ∀ D : List (List (U ⊕ Fin 4)), (∀ c ∈ D, c.length = 5) →
        D.countP (tau4 1) = 0 := by
      intro D hD
      rw [List.countP_eq_zero]
      intro c hc
      simp [tau4_len 1 (hD c hc)]
    have hD1' : ∀ c ∈ D1, c.length = 5 := fun c hc =>
      (List.eq_replicate_iff.1 hD1len).2 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    have hD2' : ∀ c ∈ D2, c.length = 5 := fun c hc =>
      (List.eq_replicate_iff.1 hD2len).2 _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    have hTl : T1.length = u / 2 := by
      have := congrArg List.length hT1len
      simpa using this
    simp only [P0, List.countP_append, List.countP_cons, List.countP_nil, h1, h2, hK, hT, hT',
      h5 D1 hD1', h5 D2 hD2', hTl]
    simp


end EvenStart

/-! ## V Lemma 44 -/

section EvenMain

theorem card_sdiff_oneFactor {V : Type*} [DecidableEq V] [Fintype V] {G : Finset (Sym2 V)}
    (hG : IsOneFactor G) : (completeEdges V \ G).card + Fintype.card V / 2 =
      (completeEdges V).card := by
  rw [Finset.card_sdiff_of_subset (fun e he => mem_completeEdges.2 (hG.1 e he))]
  have h1 := O4.card_oneFactor_mul_two hG
  have h2 : G.card ≤ (completeEdges V).card :=
    Finset.card_le_card (fun e he => mem_completeEdges.2 (hG.1 e he))
  omega

set_option maxHeartbeats 1000000 in
/-- **V Lemma 44** (`nEvenOneHamMany5s`). If `n` is even and `(M, 5^{2n-9}, n)` is an
`n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an `(M, 5^{2n-9}, n)`-decomposition.
`n ≥ 16`; for `n ∈ {16, 18}` V uses Lemma 28 (`Small28`, a hypothesis here). -/
theorem nEvenOneHamMany5s {n : ℕ} (hn : Even n) (h16 : 16 ≤ n) (hS : Small28 16 ∧ Small28 18)
    {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate (2 * n - 9) 5 ++ [n]))
    (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate (2 * n - 9) 5 ++ [n]) := by
  classical
  by_cases hsm : n = 16 ∨ n = 18
  · have hnn : nu n (M ++ List.replicate (2 * n - 9) 5 ++ [n]) = 1 := by
      unfold nu at hM ⊢
      rw [List.count_append, List.count_append, hM, List.count_replicate]
      simp
      omega
    have h5 : 3 ≤ nu 5 (M ++ List.replicate (2 * n - 9) 5 ++ [n]) := by
      unfold nu
      rw [List.count_append, List.count_append, List.count_replicate_self]
      omega
    rcases hsm with rfl | rfl
    · exact hS.1 _ hA hnn h5 (by omega)
    · exact hS.2 _ hA hnn h5 (by omega)
  obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s + 20 := ⟨(n - 20) / 2, by obtain ⟨r, hr⟩ := hn; omega⟩
  rw [show 2 * (2 * s + 20) - 9 = 4 * s + 31 by omega] at hA ⊢
  obtain ⟨hle, h1⟩ := entries5 (T := [2 * s + 20]) (by omega) (by omega) hA hM (by simp)
  obtain ⟨hMp, hR, hK⟩ := split5 hle h1
  set R := M.filter (fun m => decide (m ≤ 5))
  set K := M.filter (fun m => !decide (m ≤ 5))
  let U := Fin (2 * s + 16)
  have hU : Fintype.card U = 2 * s + 16 := Fintype.card_fin _
  have hW : Fintype.card (U ⊕ Fin 4) = 2 * s + 20 := by
    rw [Fintype.card_sum, hU, Fintype.card_fin]
  have hWev : Even (Fintype.card (U ⊕ Fin 4)) := by rw [hW]; exact ⟨s + 10, by ring⟩
  have hK' : K = [] ∨ ∃ k, K = [k] ∧ 6 ≤ k ∧ k ≤ Fintype.card U - 1 := by
    rcases hK with h | ⟨k, h, h6, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, h, h6, by rw [hU]; omega⟩
  obtain ⟨F0, P0, hP0, hL0, hl0, hc0, hc0'⟩ :=
    even_start (U := U) (by rw [hU]; exact ⟨s + 8, by ring⟩) (by rw [hU]; omega) K hK'
  rw [hU, show (2 * s + 16) / 2 = s + 8 by omega, show (2 * s + 16 - 2) / 2 = s + 7 by omega,
    show 2 * s + 16 + 4 = 2 * s + 20 by ring] at hl0
  rw [hU, show (2 * s + 16) / 2 = s + 8 by omega] at hc0 hc0'
  -- the edge count
  have hE : (completeEdges (U ⊕ Fin 4)).card = (2 * s + 20) * (s + 9) + (s + 10) := by
    rw [card_completeEdges, hW]
    exact O4.choose_two_eq (by rw [show 2 * s + 20 - 1 = 2 * s + 19 by omega]; ring)
  have hsum := hA.1.2
  rw [show (2 * s + 20 - 1) / 2 = s + 9 by omega] at hsum
  have hMs : M.sum = R.sum + K.sum := by rw [hMp.sum_eq, List.sum_append]
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul]
    at hsum
  have hF0 := card_sdiff_oneFactor hP0.oneFactor
  rw [hE, hW, show (2 * s + 20) / 2 = s + 10 by omega] at hF0
  have hP0s := hP0.packing.sum_add_card_leave
  rw [hl0] at hP0s
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul]
    at hP0s
  have hUc : (inU4 U).card = 2 * s + 16 := by rw [card_inU4, hU]
  have hleave0 : (evenLeave F0 P0).card = R.sum + 2 * (2 * s + 16) := by
    unfold evenLeave
    generalize (2 * s + 20) * (s + 9) = X at hsum hF0
    omega
  -- V Lemma 41, repeatedly
  obtain ⟨F1, P1, hP1, hl1, he1, hL1⟩ := even_grow_list hWev (inU4 U) (by omega) R F0 P0 hP0
    hL0 hR (by rw [hUc, hleave0]; omega)
  have hleave1 := evenLeave_card_eq hP0 hP1 hl1
  -- V Lemma 25, repeatedly
  obtain ⟨F2, P2, hP2, hl2, he2, hL2, hd2⟩ := even_equalize hWev (inU4 U) 4 ⟨2, rfl⟩ _ F1 P1
    le_rfl hP1 hL1 (by rw [hUc]; omega)
  -- the triangles through `∞†₁` and `∞†₂`
  have hc2 : ∀ i : Fin 4, P2.countP (tau4 i) = P0.countP (tau4 i) := fun i =>
    (countP_equivOn (he1.1.trans he2.1) (tau4 i) (fun c c' h => tau4_agree i h)
      (fun c h => tau4_meets i h)).symm
  have hτ : ∀ i : Fin 4, ∀ c ∈ P2, tau4 i c = true →
      Sum.inr i ∈ c ∧ c.length = 3 ∧ ∀ x ∈ c, x = Sum.inr i ∨ x ∈ inU4 U :=
    fun i c _ h => tau4_shape i h
  obtain ⟨D, D', hDl, hD'l, hdec⟩ := two_apex (Sum.inr 0) (Sum.inr 1) (inU4 U)
    (by simp [mem_inU4]) (by simp [mem_inU4])
    (fun e he => mem_completeEdges.1 (Finset.mem_sdiff.1 he).1) hP2.packing hL2 hd2
    (tau4 0) (tau4 1) (hτ 0) (hτ 1) (fun c h => tau4_excl h) (fun c h => tau4_len 1 h)
    (by rw [hc2, hc0, hUc]; ring) (by rw [hc2, hc0', hUc]; ring)
  rw [hUc, show (2 * s + 16) / 2 = s + 8 by omega] at hDl hD'l
  refine ((MDecomp.of_even hWev hP2.oneFactor hdec rfl).congr
    (Fintype.equivFinOfCardEq hW)).of_perm ?_
  rw [List.map_append, List.map_append, hDl, hD'l]
  -- lengths
  set Y := P2.filter (fun c => !tau4 0 c)
  have hs1 : (((P2.filter (tau4 0)).map List.length) ++ (Y.map List.length)).Perm
      (P2.map List.length) := by
    rw [← List.map_append]; exact (List.filter_append_perm _ _).map _
  have hs2 : (((Y.filter (tau4 1)).map List.length) ++
      ((Y.filter (fun c => !tau4 1 c)).map List.length)).Perm (Y.map List.length) := by
    rw [← List.map_append]; exact (List.filter_append_perm _ _).map _
  have hY1 : Y.countP (tau4 1) = s + 8 := by
    rw [List.countP_filter, ← hc0', ← hc2 1]
    apply List.countP_congr
    intro c _
    cases h : tau4 1 c
    · simp
    · simp [tau4_excl h]
  have htri0 : (P2.filter (tau4 0)).map List.length = List.replicate (s + 8) 3 := by
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, ← List.countP_eq_length_filter,
      hc2, hc0], fun l hl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
    exact (tau4_shape 0 (List.mem_filter.1 hc).2).2.1
  have htri1 : (Y.filter (tau4 1)).map List.length = List.replicate (s + 8) 3 := by
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, ← List.countP_eq_length_filter,
      hY1], fun l hl => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
    exact (tau4_shape 1 (List.mem_filter.1 hc).2).2.1
  rw [htri1] at hs2
  rw [htri0, hl2, hl1, hl0] at hs1
  have hF : (List.replicate (s + 8) 3 ++ List.replicate (s + 8) 3 ++
      (Y.filter (fun c => !tau4 1 c)).map List.length).Perm
      ([2 * s + 20, 5] ++ K ++ List.replicate (s + 8) 3 ++ List.replicate (s + 8) 3 ++
        List.replicate (s + 7) 5 ++ List.replicate (s + 7) 5 ++ R) := by
    refine List.Perm.trans ?_ hs1
    rw [List.append_assoc]
    exact List.Perm.append_left _ hs2
  have := final_perm_even hMp hF
  refine this.trans ?_
  refine List.perm_iff_count.2 (fun x => ?_)
  simp [List.count_append, List.count_replicate, List.count_cons]
  split_ifs <;> omega

end EvenMain

end O5
end Alspach
