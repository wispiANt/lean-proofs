module

public import Tuza32.Masters

@[expose] public section

/-!
# `K_N − K_5` into triangles for every `N ≡ 5 (mod 6)`

Paper: tuza32-w8-opus-gdd-route/RESULT.md (H) with tuza32-w9-sol-read/REVIEW.md ("five factors of
`K_6` fill each 6-group against the same five hole points"). `N = 6u + 5`:
* a 3-GDD `6^u` on the first `6u` points (`hasGDD6_sched`, every `u ≥ 3`: Lemma W2 with `h = 0`
  for `u ≡ 3 (mod 6)`, the 15 lean7 masters as `6^t` GDDs (`checkG 6 t 0`), and the hole trick
  on 6-groups with the same `(u, r)` choices as the 12-group schedule);
* each 6-group together with the 5 last points filled by `K_11 − K_5` (one 1-factor of `K_6`
  joined to each hole point; data, `checkG 1 6 5`).
`u = 0` is empty, `u = 1` is `K_11 − K_5`, `u = 2` (`N = 17`) is data (`checkG 1 12 5`).
`N = 53` (`u = 8`) needs no data here: master `M_8` is a `6^8` GDD.
-/

namespace Tuza32.Designs

open Finset

set_option linter.unusedSectionVars false

/-! ## Canonical `6^t s^1` designs -/

/-- Group of `x` in a `6^t s^1` design on `Fin (6t+s)`: `min t (x / 6)` (lean3 `groupG 6 t`). -/
def grp6 (t : ℕ) {n : ℕ} (x : Fin n) : ℕ := min t (x.val / 6)

def HasGDD6 (t s : ℕ) : Prop :=
  ∃ B : Finset (Finset (Fin (6 * t + s))), IsTriangleDecomposition (gdd (grp6 t)) B

theorem hasGDD6_of {t s n : ℕ} (hn : n = 6 * t + s)
    (h : ∃ B : Finset (Finset (Fin n)), IsTriangleDecomposition (gdd (grp6 t)) B) :
    HasGDD6 t s := by
  subst hn; exact h

/-- Hole trick on 6-groups (lean7 `holeTrick` with 12 replaced by 6). -/
theorem holeTrick6 {u r s : ℕ} (hout : HasGDD6 u (6 * r + s)) (hin : HasGDD6 r s) :
    HasGDD6 (u + r) s := by
  obtain ⟨B1, h1⟩ := hout
  obtain ⟨B2, h2⟩ := hin
  let f : Fin (6 * r + s) ↪ Fin (6 * u + (6 * r + s)) :=
    ⟨fun y => ⟨6 * u + y.val, by omega⟩, fun a b e => Fin.ext (by
      have := congrArg Fin.val e; simp only at this; omega)⟩
  have hfv : ∀ y, (f y).val = 6 * u + y.val := fun _ => rfl
  have hG : (gdd (grp6 r)).map f =
      holeG (grp6 (n := 6 * u + (6 * r + s)) u) u (grp6 (u + r)) := by
    ext x y
    rw [SimpleGraph.map_adj, holeG_adj]
    simp only [gdd_adj, grp6]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have := a.isLt
      have := b.isLt
      simp only [hfv]
      omega
    · rintro ⟨hx, hy, hxy⟩
      have := x.isLt
      have := y.isLt
      refine ⟨⟨x.val - 6 * u, by omega⟩, ⟨y.val - 6 * u, by omega⟩, ?_, ?_, ?_⟩
      · simp only; omega
      · ext; rw [hfv]; simp only; omega
      · ext; rw [hfv]; simp only; omega
  have h2' := h2.map f
  rw [hG] at h2'
  refine hasGDD6_of (by ring) ⟨_, holeFill h1 h2' ?_ ?_⟩
  · intro x y hxy
    simp only [grp6] at hxy ⊢
    omega
  · intro x y hxy hu
    simp only [grp6] at hxy hu ⊢
    omega

/-- Lean5's **Lemma W2** in canonical form: `6^u h^1` for `u ≡ 3 (mod 6)`, even `h ≤ 4u`. -/
theorem hasGDD6_lemmaW2 (u h : ℕ) (hu : u % 6 = 3) (hh : Even h) (hle : h ≤ 4 * u) :
    HasGDD6 u h := by
  have : NeZero u := ⟨by omega⟩
  obtain ⟨B, hB⟩ := lemmaW2 u h hu hh hle
  let f : WPt u 2 h → Fin (6 * u + h) := Sum.elim
    (fun z => ⟨6 * z.1.1.val + 2 * z.1.2.val + z.2.val, by
      have := z.1.1.val_lt; have := z.1.2.val_lt; have := z.2.isLt; omega⟩)
    (fun j => ⟨6 * u + j.val, by omega⟩)
  have hf : Function.Injective f := by
    rintro (⟨⟨x, a⟩, c⟩ | j) (⟨⟨y, b⟩, d⟩ | j') e <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at e
    · have := x.val_lt; have := y.val_lt; have := a.val_lt; have := b.val_lt
      have := c.isLt; have := d.isLt
      have e1 : x.val = y.val := by omega
      have e2 : a.val = b.val := by omega
      have e3 : c.val = d.val := by omega
      rw [ZMod.val_injective u e1, ZMod.val_injective 3 e2, Fin.ext e3]
    · have := x.val_lt; have := a.val_lt; have := c.isLt; omega
    · have := y.val_lt; have := b.val_lt; have := d.isLt; omega
    · rw [Fin.ext (by omega : j.val = j'.val)]
  refine hB.transfer f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩) ?_
  · simp [ZMod.card]; ring
  · rintro (⟨⟨x, a⟩, c⟩ | j) (⟨⟨y, b⟩, d⟩ | j') <;>
      simp only [f, wGroup, grp6, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, iff_false,
        Option.some.injEq]
    · have := x.val_lt; have := y.val_lt; have := a.val_lt; have := b.val_lt
      have := c.isLt; have := d.isLt
      rw [← (ZMod.val_injective u).eq_iff]
      omega
    · have := x.val_lt; have := a.val_lt; have := c.isLt; omega
    · have := y.val_lt; have := b.val_lt; have := d.isLt; omega
    · simp only [iff_true]; omega

/-- A checked `6^t` master is a `6^t` GDD. -/
theorem hasGDD6_master {t : ℕ} {L : List (Triangle × ℕ)}
    (h : checkG 6 t 0 (L.map Prod.fst) = true) : HasGDD6 t 0 :=
  ⟨_, designG_td (checkG_sound h)⟩

theorem hasGDD6_masters (t : ℕ)
    (ht : t ∈ ([4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 23, 24] : List ℕ)) :
    HasGDD6 t 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact hasGDD6_master master4_checked
  · exact hasGDD6_master master5_checked
  · exact hasGDD6_master master6_checked
  · exact hasGDD6_master master7_checked
  · exact hasGDD6_master master8_checked
  · exact hasGDD6_master master10_checked
  · exact hasGDD6_master master11_checked
  · exact hasGDD6_master master12_checked
  · exact hasGDD6_master master13_checked
  · exact hasGDD6_master master14_checked
  · exact hasGDD6_master master16_checked
  · exact hasGDD6_master master17_checked
  · exact hasGDD6_master master18_checked
  · exact hasGDD6_master master23_checked
  · exact hasGDD6_master master24_checked

theorem viaHole6 {u r : ℕ} (hu : u % 6 = 3) (hle : 6 * r ≤ 4 * u) (hin : HasGDD6 r 0) :
    HasGDD6 (u + r) 0 :=
  holeTrick6 (hasGDD6_lemmaW2 u (6 * r + 0) hu ⟨3 * r, by omega⟩ (by omega)) hin

/-- **`6^u` for every `u ≥ 3`.** -/
theorem hasGDD6_sched (t : ℕ) (ht : 3 ≤ t) : HasGDD6 t 0 := by
  have hM : ∀ m, m ∈ ([4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 23, 24] : List ℕ) →
      HasGDD6 m 0 := hasGDD6_masters
  have hW : ∀ m, m % 6 = 3 → HasGDD6 m 0 := fun m hm =>
    hasGDD6_lemmaW2 m 0 hm ⟨0, rfl⟩ (by omega)
  by_cases hbig : 30 ≤ t
  · have hm : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
    rcases hm with hm | hm | hm | hm | hm | hm
    · have e : t = (t - 9) + 9 := by omega
      rw [e]; exact viaHole6 (by omega) (by omega) (hW 9 (by decide))
    · have e : t = (t - 4) + 4 := by omega
      rw [e]; exact viaHole6 (by omega) (by omega) (hM 4 (by decide))
    · have e : t = (t - 5) + 5 := by omega
      rw [e]; exact viaHole6 (by omega) (by omega) (hM 5 (by decide))
    · exact hW t hm
    · have e : t = (t - 7) + 7 := by omega
      rw [e]; exact viaHole6 (by omega) (by omega) (hM 7 (by decide))
    · have e : t = (t - 8) + 8 := by omega
      rw [e]; exact viaHole6 (by omega) (by omega) (hM 8 (by decide))
  · interval_cases t
    all_goals first
      | exact hW _ (by decide)
      | exact hM _ (by decide)
      | skip
    · exact viaHole6 (u := 15) (r := 4) (by decide) (by omega) (hM 4 (by decide))
    · exact viaHole6 (u := 15) (r := 5) (by decide) (by omega) (hM 5 (by decide))
    · exact viaHole6 (u := 15) (r := 7) (by decide) (by omega) (hM 7 (by decide))
    · exact viaHole6 (u := 21) (r := 4) (by decide) (by omega) (hM 4 (by decide))
    · exact viaHole6 (u := 21) (r := 5) (by decide) (by omega) (hM 5 (by decide))
    · exact viaHole6 (u := 21) (r := 7) (by decide) (by omega) (hM 7 (by decide))
    · exact viaHole6 (u := 21) (r := 8) (by decide) (by omega) (hM 8 (by decide))

/-! ## `K_N − K_5` -/

/-- `K_N` minus the ten edges among the last five vertices. -/
def k5c (N : ℕ) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ ¬ (N - 5 ≤ x.val ∧ N - 5 ≤ y.val)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, fun h' => h.2 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem k5c_adj {N : ℕ} {x y : Fin N} :
    (k5c N).Adj x y ↔ x ≠ y ∧ ¬ (N - 5 ≤ x.val ∧ N - 5 ≤ y.val) := Iff.rfl

/-- `K_{m+5} − K_5` is the `1^m 5^1` GDD of lean3's checker. -/
theorem k5c_eq_gdd (m : ℕ) :
    k5c (1 * m + 5) = gdd (fun x : Fin (1 * m + 5) => groupG 1 m x.val) := by
  ext x y
  rw [k5c_adj, gdd_adj]
  simp only [groupG, ne_eq, Fin.ext_iff]
  omega

def k11Data : List Triangle := [(0, 5, 6), (1, 4, 6), (2, 3, 6), (1, 5, 7), (0, 2, 7), (3, 4, 7), (2, 5, 8), (1, 3, 8), (0, 4, 8), (3, 5, 9), (2, 4, 9), (0, 1, 9), (4, 5, 10), (0, 3, 10), (1, 2, 10)]
def k17Data : List Triangle := [(0, 1, 14), (0, 2, 12), (0, 3, 8), (0, 4, 16), (0, 5, 11), (0, 6, 15), (0, 7, 10), (0, 9, 13), (1, 2, 11), (1, 3, 15), (1, 4, 7), (1, 5, 10), (1, 6, 16), (1, 8, 13), (1, 9, 12), (2, 3, 10), (2, 4, 15), (2, 5, 16), (2, 6, 14), (2, 7, 13), (2, 8, 9), (3, 4, 14), (3, 5, 12), (3, 6, 9), (3, 7, 16), (3, 11, 13), (4, 5, 9), (4, 6, 8), (4, 10, 13), (4, 11, 12), (5, 6, 13), (5, 7, 15), (5, 8, 14), (6, 7, 11), (6, 10, 12), (7, 8, 12), (7, 9, 14), (8, 10, 16), (8, 11, 15), (9, 10, 15), (9, 11, 16), (10, 11, 14)]

theorem k11_checked : checkG 1 6 5 k11Data = true := by decide +kernel
theorem k17_checked : checkG 1 12 5 k17Data = true := by decide +kernel

theorem k11 : ∃ B : Finset (Finset (Fin 11)), IsTriangleDecomposition (k5c 11) B := by
  have h := designG_td (checkG_sound k11_checked)
  rw [← k5c_eq_gdd] at h
  exact ⟨_, h⟩

theorem k17 : ∃ B : Finset (Finset (Fin 17)), IsTriangleDecomposition (k5c 17) B := by
  have h := designG_td (checkG_sound k17_checked)
  rw [← k5c_eq_gdd] at h
  exact ⟨_, h⟩

/-- Fill each 6-group of a `6^u` GDD together with five new points by `K_11 − K_5`. -/
theorem k5_glue (u : ℕ) (h6 : HasGDD6 u 0)
    (h11 : ∃ B : Finset (Finset (Fin 11)), IsTriangleDecomposition (k5c 11) B) :
    ∃ B : Finset (Finset (Fin (6 * u + 5))), IsTriangleDecomposition (k5c (6 * u + 5)) B := by
  classical
  obtain ⟨B6, hB6⟩ := h6
  obtain ⟨B11, hB11⟩ := h11
  let eG : Fin (6 * u + 0) ↪ Fin (6 * u + 5) :=
    ⟨fun x => ⟨x.val, by omega⟩, fun a b e => Fin.ext (by
      have := congrArg Fin.val e; simpa using this)⟩
  let ev : ℕ → ℕ → ℕ := fun g v => if v < 6 then 6 * g + v else 6 * u + (v - 6)
  let eg : Fin u → Fin 11 ↪ Fin (6 * u + 5) := fun g =>
    ⟨fun v => ⟨ev g.val v.val, by
      have := g.isLt; have := v.isLt; simp only [ev]; split_ifs <;> omega⟩,
     fun a b e => Fin.ext (by
      have e' := congrArg Fin.val e; have := g.isLt; have := a.isLt; have := b.isLt
      simp only [ev] at e'; split_ifs at e' <;> omega)⟩
  let P : Option (Fin u) → SimpleGraph (Fin (6 * u + 5))
    | none => (gdd (grp6 u)).map eG
    | some g => (k5c 11).map (eg g)
  let BB : Option (Fin u) → Finset (Finset (Fin (6 * u + 5)))
    | none => B6.image (Finset.map eG)
    | some g => B11.image (Finset.map (eg g))
  have adjG : ∀ x y : Fin (6 * u + 5), (P none).Adj x y ↔
      x.val < 6 * u ∧ y.val < 6 * u ∧ x.val / 6 ≠ y.val / 6 := by
    intro x y
    show ((gdd (grp6 u)).map eG).Adj x y ↔ _
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have := a.isLt; have := b.isLt
      rw [gdd_adj] at hab
      simp only [grp6] at hab
      show a.val < 6 * u ∧ b.val < 6 * u ∧ a.val / 6 ≠ b.val / 6
      omega
    · rintro ⟨hx, hy, hxy⟩
      refine ⟨⟨x.val, by omega⟩, ⟨y.val, by omega⟩, ?_, Fin.ext rfl, Fin.ext rfl⟩
      rw [gdd_adj]; simp only [grp6]; omega
  have adjg : ∀ (g : Fin u) (x y : Fin (6 * u + 5)), (P (some g)).Adj x y ↔
      x.val ≠ y.val ∧ ((6 * g.val ≤ x.val ∧ x.val < 6 * g.val + 6) ∨ 6 * u ≤ x.val) ∧
      ((6 * g.val ≤ y.val ∧ y.val < 6 * g.val + 6) ∨ 6 * u ≤ y.val) ∧
      ¬ (6 * u ≤ x.val ∧ 6 * u ≤ y.val) := by
    intro g x y
    show ((k5c 11).map (eg g)).Adj x y ↔ _
    have hg := g.isLt
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      rw [k5c_adj] at hab
      have ha := a.isLt; have hb := b.isLt
      have hne : a.val ≠ b.val := fun e => hab.1 (Fin.ext e)
      have h2 := hab.2
      have ea : ((eg g) a).val = ev g.val a.val := rfl
      have eb : ((eg g) b).val = ev g.val b.val := rfl
      rw [ea, eb]
      simp only [ev]
      split_ifs <;> omega
    · rintro ⟨hne, hx, hy, hh⟩
      let inv : ℕ → ℕ := fun z => if z < 6 * u then z - 6 * g.val else z - 6 * u + 6
      have hinv : ∀ z : Fin (6 * u + 5), ((6 * g.val ≤ z.val ∧ z.val < 6 * g.val + 6) ∨
          6 * u ≤ z.val) → inv z.val < 11 ∧ ev g.val (inv z.val) = z.val := by
        intro z hz
        have := z.isLt
        simp only [inv, ev]
        split_ifs <;> omega
      obtain ⟨hxa, hxb⟩ := hinv x hx
      obtain ⟨hya, hyb⟩ := hinv y hy
      refine ⟨⟨inv x.val, hxa⟩, ⟨inv y.val, hya⟩, ?_, Fin.ext hxb, Fin.ext hyb⟩
      rw [k5c_adj]
      have := x.isLt; have := y.isLt
      refine ⟨fun e => hne ?_, ?_⟩
      · have e' := congrArg Fin.val e
        simp only at e'
        rw [← hxb, ← hyb, e']
      · simp only [inv]
        split_ifs <;> omega
  have hTD := IsTriangleDecomposition.biUnion (G := k5c (6 * u + 5)) P BB
    (fun o => match o with
      | none => hB6.map eG
      | some g => hB11.map (eg g))
    (fun o x y h => by
      rw [k5c_adj]
      cases o with
      | none =>
        rw [adjG] at h
        refine ⟨fun e => h.2.2 (by rw [e]), by omega⟩
      | some g =>
        rw [adjg] at h
        refine ⟨fun e => h.1 (by rw [e]), by omega⟩)
    (fun x y h => by
      rw [k5c_adj] at h
      have hne : x.val ≠ y.val := fun e => h.1 (Fin.ext e)
      have hx := x.isLt; have hy := y.isLt
      by_cases hxh : 6 * u ≤ x.val
      · refine ⟨some ⟨y.val / 6, by omega⟩, ?_⟩
        rw [adjg]; simp only; omega
      · by_cases hyh : 6 * u ≤ y.val
        · refine ⟨some ⟨x.val / 6, by omega⟩, ?_⟩
          rw [adjg]; simp only; omega
        · by_cases hsame : x.val / 6 = y.val / 6
          · refine ⟨some ⟨x.val / 6, by omega⟩, ?_⟩
            rw [adjg]; simp only; omega
          · exact ⟨none, (adjG x y).2 ⟨by omega, by omega, hsame⟩⟩)
    (fun o o' x y h h' => by
      cases o with
      | none =>
        cases o' with
        | none => rfl
        | some g' => rw [adjG] at h; rw [adjg] at h'; omega
      | some g =>
        cases o' with
        | none => rw [adjg] at h; rw [adjG] at h'; omega
        | some g' =>
          rw [adjg] at h h'
          congr 1
          apply Fin.ext
          omega)
  exact ⟨_, hTD⟩

/-- **`K_N − K_5` into triangles for every `N ≡ 5 (mod 6)`** (the removed `K_5` is on the last
five vertices). -/
theorem kN_minus_K5 (N : ℕ) (hN : N % 6 = 5) :
    ∃ B : Finset (Finset (Fin N)), IsTriangleDecomposition (k5c N) B := by
  obtain ⟨u, rfl⟩ : ∃ u, N = 6 * u + 5 := ⟨N / 6, by omega⟩
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ 3 ≤ u by omega) with rfl | rfl | rfl | hu
  · refine ⟨∅, fun b hb => absurd hb (Finset.notMem_empty b), fun x y h => ?_⟩
    rw [k5c_adj] at h
    exact absurd ⟨Nat.zero_le _, Nat.zero_le _⟩ h.2
  · exact k11
  · exact k17
  · exact k5_glue u (hasGDD6_sched u hu) k11

end Tuza32.Designs
