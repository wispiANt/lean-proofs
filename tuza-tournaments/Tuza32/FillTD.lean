module

public import Tuza32.HoleR
public import Tuza32.DesignSpec

@[expose] public section

/-!
# Gluing `F(n)`: the triangle decomposition (counts and the final theorem: `Fill.lean`)

Paper: tuza32-w11-opus-lower/RESULT.md §2, §4 (`family_check.py`: the GDD `12^t s^1`, each
12-group plus `u` filled with `D_14`, `S` plus `u` with `D_{s+2}`) with
tuza32-w12-sol-read/REVIEW.md ("Type counts and non-GDD witnesses").

`n = 12t + s + 2`. Labels: `S = 2 .. s+1` (filler `D_{s+2}` on `S ∪ {u}`, the identity),
group `g < t` = labels `s+2+12g .. s+13+12g` (`D_14` relabelled by `dv`), GDD point `p`
↦ label `gv p` (the hole of the GDD goes to `S`).

* `glue_td`: the union is a triangle decomposition of `fGraph n`.
* Counts: filler counts + `t` × `D_14` counts + GDD counts, where a GDD triangle with an `S`
  point `p` has the type of `p` (`keyL`) and the others are `(1,1,1)`; each `S` point is in
  `6t` GDD triangles and the GDD has `24t² + 4ts − 24t` triangles (double counting).
  `classCheck r` verifies, per class, that these add up to `table r`.
* `fdesign`: `FSpec n` for every even `n ≥ classStart (n % 12)` (`n = 64` from `N64.lean`).
-/

namespace Tuza32.Fill

open Tuza32 Tuza32.Spec Tuza32.Designs Finset

set_option linter.unusedSectionVars false

/-! ## Layout -/

theorem leaveR_congr {n m : ℕ} (h1 : nStar n = nStar m) (h2 : nTri n = nTri m) :
    leaveR n = leaveR m := by
  funext a b
  simp only [leaveR, dipBase, nSpec, h1, h2]

theorem cid_congr {n m : ℕ} (h1 : nStar n = nStar m) (h2 : nTri n = nTri m) :
    cid n = cid m := by
  funext v
  unfold cid nSpec
  rw [h1, h2]

theorem tkey_congr {n m : ℕ} (h1 : nStar n = nStar m) (h2 : nTri n = nTri m) :
    tkey n = tkey m := by
  funext ms
  unfold tkey nSpec
  rw [h1, h2, cid_congr h1 h2]

/-- Layout facts of the special group sizes in use. -/
structure SOK (s : ℕ) : Prop where
  even : s % 2 = 0
  ns : nStar (s + 2) = 0 ∨ (nStar (s + 2) = 4 ∧ 8 ≤ s)
  nt : nTri (s + 2) = 0 ∨ (nTri (s + 2) = 3 ∧ 2 * nStar (s + 2) + 6 ≤ s)
  sp : 2 * nSpec (s + 2) ≤ s
  dp : (s - 2 * nSpec (s + 2)) % 4 = 0

theorem sok_schS (r : ℕ) (hr : r % 2 = 0) (h12 : r < 12) : SOK (schS r) := by
  interval_cases r
  all_goals first
    | (exfalso; omega)
    | exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem nStar_eq {n t s : ℕ} (h : n = 12 * t + s + 2) : nStar n = nStar (s + 2) := by
  subst h; unfold nStar; split_ifs <;> omega

theorem nTri_eq {n t s : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) : nTri n = nTri (s + 2) := by
  have h1 := nStar_eq h
  have h2 := hs.ns
  subst h
  unfold nTri nPairs
  rw [h1]
  split_ifs <;> omega

theorem nSpec_eq {n t s : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) : nSpec n = nSpec (s + 2) := by
  unfold nSpec; rw [nStar_eq h, nTri_eq h hs]

theorem leave_eq {n t s : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) : leaveR n = leaveR (s + 2) :=
  leaveR_congr (nStar_eq h) (nTri_eq h hs)

theorem cid_eq {n t s : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) : cid n = cid (s + 2) :=
  cid_congr (nStar_eq h) (nTri_eq h hs)

theorem tkey_eq {n t s : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) : tkey n = tkey (s + 2) :=
  tkey_congr (nStar_eq h) (nTri_eq h hs)

theorem n14 : nStar 14 = 0 ∧ nTri 14 = 0 := by decide

/-- Away from the star and the tripole, the leave is the dipole leave. -/
theorem leaveR_dip {m a b : ℕ} (h1 : nStar m = 0 ∨ 10 ≤ b) (h2 : nTri m = 0 ∨ 2 * nStar m + 8 ≤ b) :
    leaveR m a b ↔ (dipBase m ≤ a ∧ (a - dipBase m) / 4 = (b - dipBase m) / 4 ∧
      (((a - dipBase m) % 4 = 1 ∧ (b - dipBase m) % 4 = 2) ∨
        ((a - dipBase m) % 4 = 0 ∧ (b - dipBase m) % 4 = 3))) := by
  unfold leaveR
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | h')
    · exfalso; omega
    · exfalso; omega
    · exact h'
  · intro h; exact Or.inr (Or.inr h)

/-- The cluster number of a dipole label of `F(n)`. -/
theorem cid_dip {n t s v : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) (hv : 2 ≤ v)
    (hp : nSpec (s + 2) ≤ pidx v) : cid n v = 2 + (v - 2 - 2 * nSpec (s + 2)) / 4 := by
  rw [cid_eq h hs]
  unfold cid
  have : nStar (s + 2) ≤ nSpec (s + 2) := by unfold nSpec; omega
  rw [if_neg (by omega), if_neg (by omega)]
  unfold pidx at hp ⊢
  omega

theorem cid14 {v : ℕ} (hv : 2 ≤ v) : cid 14 v = 2 + (v - 2) / 4 := by
  unfold cid nSpec
  rw [n14.1, n14.2, if_neg (by omega), if_neg (by omega)]
  unfold pidx
  omega

/-! ## Edges of `fGraph n` by piece -/

theorem req_S {n t s a b : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) (hb : b < s + 2) :
    Req n a b ↔ Req (s + 2) a b := by
  unfold Req
  rw [leave_eq h hs]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, h2, by omega, h4, h5⟩

theorem req_u {n b : ℕ} (hb : 2 ≤ b) (hbn : b < n) : Req n 1 b := by
  refine ⟨le_refl _, by omega, hbn, by omega, ?_⟩
  unfold leaveR dipBase
  omega

theorem req_cross {n t s a b : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) (ha : 2 ≤ a)
    (has : a < s + 2) (hb : s + 2 ≤ b) (hbn : b < n) : Req n a b := by
  have hsp := hs.sp; have hdp := hs.dp; have hev := hs.even
  have h1 : nStar (s + 2) = 0 ∨ 10 ≤ b := by rcases hs.ns with h' | h' <;> omega
  have h2 : nTri (s + 2) = 0 ∨ 2 * nStar (s + 2) + 8 ≤ b := by
    rcases hs.nt with h' | h' <;> omega
  refine ⟨by omega, by omega, hbn, ?_, ?_⟩
  · unfold pidx; omega
  · rw [leave_eq h hs, leaveR_dip h1 h2]
    unfold dipBase; omega

theorem req_out {n t s a b g : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) (hg : g < t)
    (ha : s + 2 + 12 * g ≤ a) (hab : a < b) (hb : b < s + 14 + 12 * g) :
    Req n a b ↔ Req 14 (a - s - 12 * g) (b - s - 12 * g) := by
  have hsp := hs.sp; have hdp := hs.dp; have hev := hs.even
  have h1 : nStar (s + 2) = 0 ∨ 10 ≤ b := by rcases hs.ns with h' | h' <;> omega
  have h2 : nTri (s + 2) = 0 ∨ 2 * nStar (s + 2) + 8 ≤ b := by
    rcases hs.nt with h' | h' <;> omega
  unfold Req
  rw [leave_eq h hs, leaveR_dip h1 h2, leaveR_dip (Or.inl n14.1) (Or.inl n14.2)]
  have e14 : dipBase 14 = 2 := by decide
  rw [e14]
  unfold dipBase pidx
  constructor
  · rintro ⟨-, -, -, h4, h5⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨-, -, -, h4, h5⟩
    refine ⟨by omega, hab, by omega, by omega, by omega⟩

theorem req_out2 {n t s a b : ℕ} (h : n = 12 * t + s + 2) (hs : SOK s) (ha : s + 2 ≤ a)
    (hab : a < b) (hbn : b < n) (hd : (a - s - 2) / 12 ≠ (b - s - 2) / 12) : Req n a b := by
  have hsp := hs.sp; have hdp := hs.dp; have hev := hs.even
  have h1 : nStar (s + 2) = 0 ∨ 10 ≤ b := by rcases hs.ns with h' | h' <;> omega
  have h2 : nTri (s + 2) = 0 ∨ 2 * nStar (s + 2) + 8 ≤ b := by
    rcases hs.nt with h' | h' <;> omega
  refine ⟨by omega, hab, hbn, ?_, ?_⟩
  · unfold pidx; omega
  · rw [leave_eq h hs, leaveR_dip h1 h2]; unfold dipBase; omega

/-! ## The three pieces -/

/-- Label of GDD point `p` (`p ≥ 12t` is the hole, sent to `S`). -/
def gv (t s p : ℕ) : ℕ := if p < 12 * t then s + 2 + p else p - 12 * t + 2
/-- Label of `D_14` vertex `v` in group `g`. -/
def dv (s g v : ℕ) : ℕ := if v < 2 then v else s + 12 * g + v
/-- GDD group of a label (`t` for `S`). -/
def GLab (t s z : ℕ) : ℕ := if z < s + 2 then t else (z - s - 2) / 12

def eS (t s n : ℕ) (h : n = 12 * t + s + 2) : Fin (s + 2) ↪ Fin n :=
  ⟨fun v => ⟨v.val, by have := v.isLt; omega⟩, fun a b e => Fin.ext (by
    have := congrArg Fin.val e; simpa using this)⟩

def eD (t s n : ℕ) (h : n = 12 * t + s + 2) (g : Fin t) : Fin 14 ↪ Fin n :=
  ⟨fun v => ⟨dv s g.val v.val, by
      have := v.isLt; have := g.isLt; unfold dv; split_ifs <;> omega⟩,
   fun a b e => Fin.ext (by
      have e' := congrArg Fin.val e; have := a.isLt; have := b.isLt
      simp only [dv] at e'; split_ifs at e' <;> omega)⟩

def eG (t s n : ℕ) (h : n = 12 * t + s + 2) : Fin (12 * t + s) ↪ Fin n :=
  ⟨fun p => ⟨gv t s p.val, by have := p.isLt; unfold gv; split_ifs <;> omega⟩,
   fun a b e => Fin.ext (by
      have e' := congrArg Fin.val e; have := a.isLt; have := b.isLt
      simp only [gv] at e'; split_ifs at e' <;> omega)⟩

theorem grp12_eq {t s : ℕ} (p : Fin (12 * t + s)) :
    grp12 t p = if p.val < 12 * t then p.val / 12 else t := by
  unfold grp12
  split_ifs with hp
  · exact min_eq_right (by omega)
  · exact min_eq_left (by omega)

variable {t s n : ℕ}

def pieceG (h : n = 12 * t + s + 2) : Option (Option (Fin t)) → SimpleGraph (Fin n)
  | none => (gdd (grp12 t)).map (eG t s n h)
  | some none => (fGraph (s + 2)).map (eS t s n h)
  | some (some g) => (fGraph 14).map (eD t s n h g)

def pieceB (h : n = 12 * t + s + 2) (BS : Finset (Finset (Fin (s + 2))))
    (B14 : Finset (Finset (Fin 14))) (B0 : Finset (Finset (Fin (12 * t + s)))) :
    Option (Option (Fin t)) → Finset (Finset (Fin n))
  | none => B0.image (Finset.map (eG t s n h))
  | some none => BS.image (Finset.map (eS t s n h))
  | some (some g) => B14.image (Finset.map (eD t s n h g))

/-- Push forward of `fGraph m` along a strictly monotone relabelling. -/
theorem mapF_adj {m n : ℕ} (e : Fin m ↪ Fin n) (ev : ℕ → ℕ)
    (hev : ∀ v : Fin m, (e v).val = ev v.val) (hmono : ∀ a b, a < b → b < m → ev a < ev b)
    (x y : Fin n) :
    ((fGraph m).map e).Adj x y ↔ ∃ a b, a < b ∧ b < m ∧ Req m a b ∧
      ev a = min x.val y.val ∧ ev b = max x.val y.val := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a', b', hr, rfl, rfl⟩
    have hr' : Req m (min a'.val b'.val) (max a'.val b'.val) := hr
    rw [hev, hev]
    rcases lt_trichotomy a'.val b'.val with hl | hl | hl
    · have := hmono _ _ hl b'.isLt
      rw [min_eq_left hl.le, max_eq_right hl.le] at hr'
      exact ⟨a'.val, b'.val, hl, b'.isLt, hr', (min_eq_left this.le).symm, (max_eq_right this.le).symm⟩
    · exfalso; have := hr'.2.1; rw [hl, min_self, max_self] at this; exact lt_irrefl _ this
    · have := hmono _ _ hl a'.isLt
      rw [min_eq_right hl.le, max_eq_left hl.le] at hr'
      exact ⟨b'.val, a'.val, hl, a'.isLt, hr', (min_eq_right this.le).symm, (max_eq_left this.le).symm⟩
  · rintro ⟨a, b, hab, hb, hr, ha', hb'⟩
    rcases le_total x.val y.val with hxy | hxy
    · rw [min_eq_left hxy] at ha'; rw [max_eq_right hxy] at hb'
      refine ⟨⟨a, by omega⟩, ⟨b, hb⟩, ?_, Fin.ext (by rw [hev]; exact ha'),
        Fin.ext (by rw [hev]; exact hb')⟩
      show Req m (min a b) (max a b)
      rwa [min_eq_left hab.le, max_eq_right hab.le]
    · rw [min_eq_right hxy] at ha'; rw [max_eq_left hxy] at hb'
      refine ⟨⟨b, hb⟩, ⟨a, by omega⟩, ?_, Fin.ext (by rw [hev]; exact hb'),
        Fin.ext (by rw [hev]; exact ha')⟩
      show Req m (min b a) (max b a)
      rwa [min_eq_right hab.le, max_eq_left hab.le]

/-- Nat-level description of the pieces, on `a = min`, `b = max`. -/
abbrev PS (s a b : ℕ) : Prop := b < s + 2 ∧ Req (s + 2) a b
abbrev PD (s g a b : ℕ) : Prop :=
  ∃ a' b', a' < b' ∧ b' < 14 ∧ Req 14 a' b' ∧ dv s g a' = a ∧ dv s g b' = b
abbrev PG (t s a b : ℕ) : Prop := 2 ≤ a ∧ 2 ≤ b ∧ GLab t s a ≠ GLab t s b

abbrev Pred (t s : ℕ) : Option (Option (Fin t)) → ℕ → ℕ → Prop
  | none => PG t s
  | some none => PS s
  | some (some g) => PD s g.val

theorem dv_mono {s g a b : ℕ} (hab : a < b) : dv s g a < dv s g b := by
  unfold dv; split_ifs <;> omega

theorem pieceG_adj (h : n = 12 * t + s + 2) (o : Option (Option (Fin t))) (x y : Fin n) :
    (pieceG h o).Adj x y ↔ Pred t s o (min x.val y.val) (max x.val y.val) := by
  match o with
  | none =>
    show ((gdd (grp12 t)).map (eG t s n h)).Adj x y ↔ PG t s _ _
    rw [SimpleGraph.map_adj]
    unfold PG
    constructor
    · rintro ⟨p, q, hpq, rfl, rfl⟩
      rw [gdd_adj, grp12_eq, grp12_eq] at hpq
      have := p.isLt; have := q.isLt
      show 2 ≤ min (gv t s p.val) (gv t s q.val) ∧ 2 ≤ max (gv t s p.val) (gv t s q.val) ∧
        GLab t s (min (gv t s p.val) (gv t s q.val)) ≠ GLab t s (max (gv t s p.val) (gv t s q.val))
      rcases le_total (gv t s p.val) (gv t s q.val) with hl | hl
      · rw [min_eq_left hl, max_eq_right hl]
        simp only [gv, GLab] at hl ⊢
        split_ifs at hpq hl ⊢ <;> omega
      · rw [min_eq_right hl, max_eq_left hl]
        simp only [gv, GLab] at hl ⊢
        split_ifs at hpq hl ⊢ <;> omega
    · rintro ⟨hx, hy, hxy⟩
      let gi : ℕ → ℕ := fun z => if z < s + 2 then z - 2 + 12 * t else z - s - 2
      have hgi : ∀ z : Fin n, 2 ≤ z.val → gi z.val < 12 * t + s ∧ gv t s (gi z.val) = z.val := by
        intro z hz; have := z.isLt; simp only [gi, gv]; split_ifs <;> omega
      have hx' : 2 ≤ x.val := le_trans hx (min_le_left _ _)
      have hy' : 2 ≤ y.val := le_trans hx (min_le_right _ _)
      obtain ⟨hx1, hx2⟩ := hgi x hx'
      obtain ⟨hy1, hy2⟩ := hgi y hy'
      refine ⟨⟨gi x.val, hx1⟩, ⟨gi y.val, hy1⟩, ?_, Fin.ext hx2, Fin.ext hy2⟩
      rw [gdd_adj, grp12_eq, grp12_eq]
      have := x.isLt; have := y.isLt
      show (if gi x.val < 12 * t then gi x.val / 12 else t) ≠
        (if gi y.val < 12 * t then gi y.val / 12 else t)
      rcases le_total x.val y.val with hl | hl
      · rw [min_eq_left hl, max_eq_right hl] at hxy
        unfold GLab at hxy
        simp only [gi]
        split_ifs at hxy ⊢ <;> omega
      · rw [min_eq_right hl, max_eq_left hl] at hxy
        unfold GLab at hxy
        simp only [gi]
        split_ifs at hxy ⊢ <;> omega
  | some none =>
    show ((fGraph (s + 2)).map (eS t s n h)).Adj x y ↔ PS s _ _
    rw [mapF_adj (eS t s n h) id (fun _ => rfl) (fun a b hab _ => hab)]
    unfold PS
    constructor
    · rintro ⟨a, b, -, hb, hr, ha, hb'⟩
      simp only [id] at ha hb'
      rw [← ha, ← hb']; exact ⟨hb, hr⟩
    · rintro ⟨hb, hr⟩; exact ⟨_, _, hr.2.1, hb, hr, rfl, rfl⟩
  | some (some g) =>
    show ((fGraph 14).map (eD t s n h g)).Adj x y ↔ PD s g.val _ _
    rw [mapF_adj (eD t s n h g) (dv s g.val) (fun _ => rfl) (fun a b hab _ => dv_mono hab)]

/-- Each edge of `fGraph n` is in exactly one piece (on `a ≤ b < n`). -/
theorem pred_sub (h : n = 12 * t + s + 2) (hs : SOK s) (o : Option (Option (Fin t))) {a b : ℕ}
    (hab : a ≤ b) (hbn : b < n) (hp : Pred t s o a b) : Req n a b := by
  match o with
  | none =>
    obtain ⟨ha, hb, hd⟩ := hp
    unfold GLab at hd
    split_ifs at hd with h1 h2 h2
    · exact absurd rfl hd
    · exact req_cross h hs ha h1 (by omega) hbn
    · omega
    · exact req_out2 h hs (by omega) (by omega) hbn hd
  | some none =>
    obtain ⟨hb, hr⟩ := hp
    exact (req_S h hs hb).2 hr
  | some (some g) =>
    obtain ⟨a', b', hab', hb', hr, rfl, rfl⟩ := hp
    have hg := g.isLt
    have h1 := hr.1
    by_cases ha2 : a' < 2
    · have : a' = 1 := by omega
      subst this
      unfold dv; rw [if_pos (by omega), if_neg (by omega)]
      exact req_u (by omega) (by unfold dv at hbn; rw [if_neg (by omega)] at hbn; exact hbn)
    · have ea : dv s g.val a' = s + 12 * g.val + a' := by unfold dv; rw [if_neg ha2]
      have eb : dv s g.val b' = s + 12 * g.val + b' := by unfold dv; rw [if_neg (by omega)]
      rw [eb] at hbn
      rw [ea, eb, req_out h hs hg (by omega) (by omega) (by omega)]
      rwa [show s + 12 * g.val + a' - s - 12 * g.val = a' by omega,
        show s + 12 * g.val + b' - s - 12 * g.val = b' by omega]

theorem pred_ex (h : n = 12 * t + s + 2) (hs : SOK s) {a b : ℕ} (hbn : b < n)
    (hr : Req n a b) : ∃ o, Pred t s o a b := by
  have h1 := hr.1
  have hab := hr.2.1
  by_cases hb : b < s + 2
  · exact ⟨some none, hb, (req_S h hs hb).1 hr⟩
  by_cases ha1 : a = 1
  · subst ha1
    refine ⟨some (some ⟨(b - s - 2) / 12, by omega⟩), 1, b - s - 12 * ((b - s - 2) / 12),
      by omega, by omega, req_u (by omega) (by omega), by simp [dv], ?_⟩
    simp only [dv]; split_ifs <;> omega
  by_cases has : a < s + 2
  · refine ⟨none, by omega, by omega, ?_⟩
    unfold GLab; rw [if_pos has, if_neg hb]; omega
  by_cases hsame : (a - s - 2) / 12 = (b - s - 2) / 12
  · have hg : (a - s - 2) / 12 < t := by omega
    refine ⟨some (some ⟨(a - s - 2) / 12, hg⟩), a - s - 12 * ((a - s - 2) / 12),
      b - s - 12 * ((a - s - 2) / 12), by omega, by omega, ?_, ?_, ?_⟩
    · exact (req_out h hs hg (by omega) hab (by omega)).1 hr
    · simp only [dv]; split_ifs <;> omega
    · simp only [dv]; split_ifs <;> omega
  · refine ⟨none, by omega, by omega, ?_⟩
    unfold GLab; rw [if_neg has, if_neg hb]; exact hsame

/-- The piece an edge `a ≤ b` belongs to. -/
def idx (s a b : ℕ) : Option (Option ℕ) :=
  if b < s + 2 then some none
  else if a < 2 ∨ (s + 2 ≤ a ∧ (a - s - 2) / 12 = (b - s - 2) / 12) then some (some ((b - s - 2) / 12))
  else none

theorem pred_idx {o : Option (Option (Fin t))} {a b : ℕ} (hab : a ≤ b) (hp : Pred t s o a b) :
    o.map (Option.map Fin.val) = idx s a b := by
  match o, hp with
  | none, hp =>
    obtain ⟨ha, hb, hd⟩ := hp
    show none = idx s a b
    unfold idx
    unfold GLab at hd
    split_ifs at hd ⊢ <;> first | rfl | (exfalso; omega)
  | some none, hp =>
    obtain ⟨hb, -⟩ := hp
    show some none = idx s a b
    unfold idx
    rw [if_pos hb]
  | some (some g), hp =>
    obtain ⟨a', b', hab', hb', hr, ea, eb⟩ := hp
    show some (some g.val) = idx s a b
    have := hr.1
    unfold idx
    unfold dv at ea eb
    split_ifs at ea eb ⊢ <;> first | (exfalso; omega) | (congr 2; omega)

theorem pred_uniq {o o' : Option (Option (Fin t))} {a b : ℕ} (hab : a ≤ b)
    (hp : Pred t s o a b) (hp' : Pred t s o' a b) : o = o' :=
  Option.map_injective (Option.map_injective Fin.val_injective)
    ((pred_idx hab hp).trans (pred_idx hab hp').symm)

theorem pieces_td (h : n = 12 * t + s + 2)
    {BS : Finset (Finset (Fin (s + 2)))} (hS : IsTriangleDecomposition (fGraph (s + 2)) BS)
    {B14 : Finset (Finset (Fin 14))} (hD : IsTriangleDecomposition (fGraph 14) B14)
    {B0 : Finset (Finset (Fin (12 * t + s)))} (hG : IsTriangleDecomposition (gdd (grp12 t)) B0)
    (o : Option (Option (Fin t))) :
    IsTriangleDecomposition (pieceG h o) (pieceB h BS B14 B0 o) :=
  match o with
  | none => hG.map (eG t s n h)
  | some none => hS.map (eS t s n h)
  | some (some g) => hD.map (eD t s n h g)

/-- **The union of the pieces decomposes `fGraph n`.** -/
theorem glue_td (h : n = 12 * t + s + 2) (hs : SOK s)
    {BS : Finset (Finset (Fin (s + 2)))} (hS : IsTriangleDecomposition (fGraph (s + 2)) BS)
    {B14 : Finset (Finset (Fin 14))} (hD : IsTriangleDecomposition (fGraph 14) B14)
    {B0 : Finset (Finset (Fin (12 * t + s)))} (hG : IsTriangleDecomposition (gdd (grp12 t)) B0) :
    IsTriangleDecomposition (fGraph n) (univ.biUnion (pieceB h BS B14 B0)) := by
  refine IsTriangleDecomposition.biUnion (pieceG h) (pieceB h BS B14 B0)
    (pieces_td h hS hD hG) (fun o x y hxy => ?_) (fun x y hxy => ?_) (fun o o' x y h1 h2 => ?_)
  · rw [pieceG_adj] at hxy
    exact pred_sub h hs o (min_le_max) (max_lt x.isLt y.isLt) hxy
  · obtain ⟨o, ho⟩ := pred_ex h hs (max_lt x.isLt y.isLt) hxy
    exact ⟨o, (pieceG_adj h o x y).2 ho⟩
  · rw [pieceG_adj] at h1 h2
    exact pred_uniq min_le_max h1 h2

theorem pieces_disj (h : n = 12 * t + s + 2)
    {BS : Finset (Finset (Fin (s + 2)))} (hS : IsTriangleDecomposition (fGraph (s + 2)) BS)
    {B14 : Finset (Finset (Fin 14))} (hD : IsTriangleDecomposition (fGraph 14) B14)
    {B0 : Finset (Finset (Fin (12 * t + s)))} (hG : IsTriangleDecomposition (gdd (grp12 t)) B0)
    {o o' : Option (Option (Fin t))} (hne : o ≠ o') :
    Disjoint (pieceB h BS B14 B0 o) (pieceB h BS B14 B0 o') := by
  rw [Finset.disjoint_left]
  intro b hb hb'
  obtain ⟨h3, hc⟩ := (pieces_td h hS hD hG o).1 b hb
  obtain ⟨-, hc'⟩ := (pieces_td h hS hD hG o').1 b hb'
  obtain ⟨x, y, z, hxy, -, -, rfl⟩ := Finset.card_eq_three.1 h3
  have h1 := hc x (by simp) y (by simp) hxy
  have h2 := hc' x (by simp) y (by simp) hxy
  rw [pieceG_adj] at h1 h2
  exact hne (pred_uniq min_le_max h1 h2)

end Tuza32.Fill
