module

public import Alspach.AsymMerge

@[expose] public section

/-!
# Asym Lemma 2.15 (equitable step), `n` odd

Bryant-Horsley 2010, Lemma 2.15 (p. 1266): if `deg_L(u) + 2 ≤ deg_L(v)`, a `(u, v)`-switch whose
origin and terminus are both neighbours of `v` gives a packing with `deg_{L'}(u) = deg_L(u) + 2`,
`deg_{L'}(v) = deg_L(v) - 2` and all other degrees unchanged.

The paper says such a switch "exists since `deg_L(u) + 2 ≤ deg_L(v)`". The proof here
(`exists_pair_inside`): write `Z = Z_v ⊔ Z_u` (the vertices of `Z` adjacent to `v`, resp. `u`).
`|N(v)| = |Z_v| + |R_v|` and `|N(u)| = |Z_u| + |R_u|` with `R_v ≅ R_u` by the swap `u ↔ v`
(common neighbours, and `u`/`v` themselves when `uv ∈ L`). If no switch pair lay inside `Z_v`,
the pairing would inject `Z_v` into `Z_u`, so `deg v ≤ deg u`.

Main result: `asym_2_15`. The component-count claims (i)-(iii) are in AsymEquitFull.
-/

namespace Alspach

open Finset

section Degrees

variable {V : Type*} [DecidableEq V]

theorem deg_eq_card_nbr [Fintype V] (L : Finset (Sym2 V)) (v : V) :
    deg L v = (Finset.univ.filter (fun y => s(v, y) ∈ L)).card := by
  unfold deg
  have hinj : Function.Injective (fun y : V => s(v, y)) := fun a b h => Sym2.congr_right.1 h
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨he, hv⟩
    exact ⟨Sym2.Mem.other hv, by rw [Sym2.other_spec]; exact he, Sym2.other_spec hv⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, Sym2.mem_mk_left _ _⟩

theorem deg_symmDiff_add2 {L T : Finset (Sym2 V)} {w : V} {a b : Sym2 V} (ha : a ∈ T)
    (hb : b ∈ T) (haL : a ∉ L) (hbL : b ∉ L) (hab : a ≠ b) (hwa : w ∈ a) (hwb : w ∈ b)
    (hT : ∀ e ∈ T, w ∈ e → e = a ∨ e = b) : deg (symmDiff L T) w = deg L w + 2 := by
  unfold deg
  have key : (symmDiff L T).filter (fun e => w ∈ e) =
      insert a (insert b (L.filter (fun e => w ∈ e))) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_insert]
    constructor
    · rintro ⟨(⟨h1, _⟩ | ⟨h1, _⟩), hw⟩
      · exact Or.inr (Or.inr ⟨h1, hw⟩)
      · rcases hT e h1 hw with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨h1, hw⟩)
      · subst h; exact ⟨Or.inr ⟨ha, haL⟩, hwa⟩
      · subst h; exact ⟨Or.inr ⟨hb, hbL⟩, hwb⟩
      · refine ⟨Or.inl ⟨h1, fun h => ?_⟩, hw⟩
        rcases hT e h hw with h' | h'
        · exact haL (h' ▸ h1)
        · exact hbL (h' ▸ h1)
  have h1 : b ∉ L.filter (fun e => w ∈ e) := fun h => hbL (Finset.mem_filter.1 h).1
  have h2 : a ∉ insert b (L.filter (fun e => w ∈ e)) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hab h
    · exact haL (Finset.mem_filter.1 h).1
  rw [key]
  have e1 := Finset.card_insert_of_notMem h2
  have e2 := Finset.card_insert_of_notMem h1
  omega

theorem deg_symmDiff_sub2 {L T : Finset (Sym2 V)} {w : V} {a b : Sym2 V} (ha : a ∈ T)
    (hb : b ∈ T) (haL : a ∈ L) (hbL : b ∈ L) (hab : a ≠ b) (hwa : w ∈ a) (hwb : w ∈ b)
    (hT : ∀ e ∈ T, w ∈ e → e = a ∨ e = b) : deg (symmDiff L T) w + 2 = deg L w := by
  unfold deg
  have key : (symmDiff L T).filter (fun e => w ∈ e) =
      ((L.filter (fun e => w ∈ e)).erase a).erase b := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_erase]
    constructor
    · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), hw⟩
      · exact ⟨fun h => h2 (h ▸ hb), fun h => h2 (h ▸ ha), h1, hw⟩
      · rcases hT e h1 hw with h | h
        · exact absurd (h ▸ haL) h2
        · exact absurd (h ▸ hbL) h2
    · rintro ⟨h1, h2, h3, hw⟩
      refine ⟨Or.inl ⟨h3, fun h => ?_⟩, hw⟩
      rcases hT e h hw with h' | h'
      · exact h2 h'
      · exact h1 h'
  have hma : a ∈ L.filter (fun e => w ∈ e) := Finset.mem_filter.2 ⟨haL, hwa⟩
  have hmb : b ∈ (L.filter (fun e => w ∈ e)).erase a :=
    Finset.mem_erase.2 ⟨fun h => hab h.symm, Finset.mem_filter.2 ⟨hbL, hwb⟩⟩
  rw [key]
  have e1 := Finset.card_erase_of_mem hma
  have e2 := Finset.card_erase_of_mem hmb
  have e3 := Finset.card_pos.2 ⟨a, hma⟩
  have e4 := Finset.card_pos.2 ⟨b, hmb⟩
  omega

theorem swap_nbr {L : Finset (Sym2 V)} (hnl : ∀ x, s(x, x) ∉ L) {u v y : V}
    (h : s(v, y) ∈ L ∧ (s(u, y) ∈ L ∨ y = u)) :
    s(u, Equiv.swap u v y) ∈ L ∧ (s(v, Equiv.swap u v y) ∈ L ∨ Equiv.swap u v y = v) := by
  by_cases hyu : y = u
  · subst hyu
    rw [Equiv.swap_apply_left]
    exact ⟨by rw [Sym2.eq_swap]; exact h.1, Or.inr rfl⟩
  · by_cases hyv : y = v
    · subst hyv
      exact absurd h.1 (hnl _)
    · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
      exact ⟨h.2.resolve_right hyu, Or.inl h.1⟩

/-- The counting step behind "such a switch exists since `deg_L(u) + 2 ≤ deg_L(v)`": for any
pairing `f` of `Z(L, u, v)` (fixed-point-free involution), some pair lies inside `N(v)`. -/
theorem exists_pair_inside [Fintype V] {L : Finset (Sym2 V)} (hnl : ∀ x, s(x, x) ∉ L)
    {u v : V} (f : V → V)
    (hf : ∀ y, InZ L u v y → InZ L u v (f y) ∧ f y ≠ y ∧ f (f y) = y)
    (hdeg : deg L u < deg L v) :
    ∃ y, InZ L u v y ∧ s(v, y) ∈ L ∧ s(v, f y) ∈ L := by
  classical
  by_contra hno
  push_neg at hno
  have hNv := deg_eq_card_nbr L v
  have hNu := deg_eq_card_nbr L u
  have hv := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun y => s(v, y) ∈ L)) (fun y => s(u, y) ∈ L ∨ y = u)
  have hu := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun y => s(u, y) ∈ L)) (fun y => s(v, y) ∈ L ∨ y = v)
  have hR : ((Finset.univ.filter (fun y => s(v, y) ∈ L)).filter
        (fun y => s(u, y) ∈ L ∨ y = u)).card =
      ((Finset.univ.filter (fun y => s(u, y) ∈ L)).filter
        (fun y => s(v, y) ∈ L ∨ y = v)).card := by
    apply Finset.card_nbij' (Equiv.swap u v) (Equiv.swap u v)
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact swap_nbr hnl hy
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have h := swap_nbr hnl (u := v) (v := u) hy
      rwa [Equiv.swap_comm] at h
    · intro y _
      exact Equiv.swap_apply_self _ _ _
    · intro y _
      exact Equiv.swap_apply_self _ _ _
  have hZ : ((Finset.univ.filter (fun y => s(v, y) ∈ L)).filter
        (fun y => ¬ (s(u, y) ∈ L ∨ y = u))).card ≤
      ((Finset.univ.filter (fun y => s(u, y) ∈ L)).filter
        (fun y => ¬ (s(v, y) ∈ L ∨ y = v))).card := by
    have hzv : ∀ y, s(v, y) ∈ L → ¬ (s(u, y) ∈ L ∨ y = u) → InZ L u v y := by
      intro y h1 h2
      refine ⟨fun h => h2 (Or.inr h), fun h => hnl v (h ▸ h1), Or.inr ⟨h1, fun h => h2 (Or.inl h)⟩⟩
    apply Finset.card_le_card_of_injOn f
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hzy := hzv y hy.1 hy.2
      obtain ⟨hfz, -, -⟩ := hf y hzy
      have hn := hno y hzy hy.1
      obtain ⟨h1, h2, h3⟩ := hfz
      rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact ⟨h3, fun h => h.elim hn h2⟩
      · exact absurd h3 hn
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 := (hf a (hzv a ha.1 ha.2)).2.2
      have h2 := (hf b (hzv b hb.1 hb.2)).2.2
      rw [← h1, ← h2, hab]
  omega

end Degrees

section A215

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Asym Lemma 2.15** (`n` odd), degree part. If `deg_L(u) + 2 ≤ deg_L(v)`, the
`(u, v)`-switch with origin `y` and terminus `z`, both neighbours of `v` (and not of `u`), gives
`P'` with the same lengths, equivalent to `P` off `{u, v}`, leave `L ∆ {uy, vy, uz, vz}`
(`vy`, `vz` leave, `uy`, `uz` enter), `deg_{L'}(u) = deg_L(u) + 2`,
`deg_{L'}(v) + 2 = deg_L(v)` and every other degree unchanged. -/
theorem asym_2_15 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {u v : V}
    (hdeg : deg (leave (completeEdges V) P) u + 2 ≤ deg (leave (completeEdges V) P) v) :
    ∃ (P' : List (List V)) (y z : V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOn {x | x ≠ u ∧ x ≠ v} P P' ∧
      y ≠ z ∧ y ≠ u ∧ z ≠ u ∧ y ≠ v ∧ z ≠ v ∧
      s(v, y) ∈ leave (completeEdges V) P ∧ s(v, z) ∈ leave (completeEdges V) P ∧
      s(u, y) ∉ leave (completeEdges V) P ∧ s(u, z) ∉ leave (completeEdges V) P ∧
      leave (completeEdges V) P' = symmDiff (leave (completeEdges V) P)
        {s(u, y), s(v, y), s(u, z), s(v, z)} ∧
      deg (leave (completeEdges V) P') u = deg (leave (completeEdges V) P) u + 2 ∧
      deg (leave (completeEdges V) P') v + 2 = deg (leave (completeEdges V) P) v ∧
      ∀ x, x ≠ u → x ≠ v →
        deg (leave (completeEdges V) P') x = deg (leave (completeEdges V) P) x := by
  have huv : u ≠ v := by
    rintro rfl
    omega
  have hnl : ∀ x, s(x, x) ∉ leave (completeEdges V) P := fun x h =>
    (mem_completeEdges.1 (leave_subset h)) (Sym2.mk_isDiag_iff.2 rfl)
  obtain ⟨hZf, -⟩ := exists_switch huv hP
  obtain ⟨y, hy, hvy, hvz⟩ := exists_pair_inside hnl (pairZ u v P) (fun y hy => hZf y hy)
    (by omega)
  obtain ⟨P', hP', hlen, heq, hZz, hzy, hL', hdeg'⟩ := switch_spec huv hP hy
  obtain ⟨z, hz⟩ : ∃ z, pairZ u v P y = z := ⟨_, rfl⟩
  rw [hz] at hvz hZz hzy hL'
  have huy : s(u, y) ∉ leave (completeEdges V) P :=
    hy.2.2.elim (fun h => absurd hvy h.2) (fun h => h.2)
  have huz : s(u, z) ∉ leave (completeEdges V) P :=
    hZz.2.2.elim (fun h => absurd hvz h.2) (fun h => h.2)
  have hyz : y ≠ z := fun h => hzy h.symm
  refine ⟨P', y, z, hP', hlen, heq, hyz, hy.1, hZz.1, hy.2.1, hZz.2.1, hvy, hvz, huy, huz, hL',
    ?_, ?_, fun x hxu hxv => hdeg' x hxu hxv⟩
  · rw [hL']
    refine deg_symmDiff_add2 (by simp) (by simp) huy huz
      (fun h => hyz (Sym2.congr_right.1 h)) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) ?_
    intro e he hue
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [Sym2.mem_iff] at hue
      rcases hue with h | h
      · exact absurd h huv
      · exact absurd h.symm hy.1
    · exact Or.inr rfl
    · rw [Sym2.mem_iff] at hue
      rcases hue with h | h
      · exact absurd h huv
      · exact absurd h.symm hZz.1
  · rw [hL']
    refine deg_symmDiff_sub2 (by simp) (by simp) hvy hvz
      (fun h => hyz (Sym2.congr_right.1 h)) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) ?_
    intro e he hve
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [Sym2.mem_iff] at hve
      rcases hve with h | h
      · exact absurd h.symm huv
      · exact absurd h.symm hy.2.1
    · exact Or.inl rfl
    · rw [Sym2.mem_iff] at hve
      rcases hve with h | h
      · exact absurd h.symm huv
      · exact absurd h.symm hZz.2.1
    · exact Or.inr rfl

end A215

end Alspach
