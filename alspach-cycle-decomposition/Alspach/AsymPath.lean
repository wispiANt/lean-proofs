module

public import Alspach.ChainComp

@[expose] public section

/-!
# Asym Lemma 2.3 (path split), `n` odd

Bryant-Horsley, "An asymptotic solution to the cycle decomposition problem for complete graphs",
JCTA 117 (2010), Lemma 2.3 (p. 1261). Packings are cycle packings of `K_V` (`IsPacking
(completeEdges V) P`), so this is the `n` odd case, as for `exists_switch`.

## The switch, as later lemmas use it (`switch_spec`)
`exists_switch` (Long Lemma 2.1 = V Lemma 24) packaged: for `u ∈ Z(P, α, β)` the switch with
origin `u` has terminus `v = pairZ α β P u ∈ Z`, `v ≠ u`; the new packing has the same cycle
lengths in the same order, is equivalent to `P` off `{α, β}`, its leave is
`L ∆ {αu, βu, αv, βv}`, and every vertex other than `α`, `β` keeps its leave degree.

## Lemma 2.3
The leave `L` (= its only non-trivial component `H`; isolated vertices are not edges) is the
path `P = [x0, x1, …, x_{k-1}, xk]` together with the path `[x0 = y0, y1, …, y_{e-k-1}, xk]`
whose edges are `E(H) \ E(P)` (the proof's first line: both ends have degree 2, so the rest of
`H` is a path from `x0` to `xk`). In Lean: `P = x0 :: x1 :: (am ++ [xl, xk])` (`xl = x_{k-1}`,
`k = |am| + 3`), the other path `x0 :: y1 :: (bm ++ [yl, xk])` (`yl = y_{e-k-1}`,
`e - k = |bm| + 3`), edge-disjoint, `L` their edge set.

Two side conditions the paper leaves implicit:
* `x1 ≠ yl`: otherwise `x1` is adjacent to both `x0` and `xk`, so `x1 ∉ Z` and the switch with
  origin `x1` does not exist (example: `P = [x0, x1, x2, x3]`, other path `[x0, y1, x1, x3]`).
* `e - k ≥ 3` is built into the form of the second path. For `e - k ≤ 2` the terminus is forced
  to be `x_{k-1}` (`y1` would be adjacent to both ends), so the lemma's conclusion is vacuous.

Main results: `switch_spec`, `asym_2_3`.
-/

namespace Alspach

open Finset

section SwitchApply

variable {V : Type*} [DecidableEq V]

theorem SwitchedCycle.length_eq' {α β : V} {c c' : List V} (h : SwitchedCycle α β c c') :
    c'.length = c.length := by
  obtain ⟨h0, h1, h2⟩ := h
  by_cases ha : α ∈ c <;> by_cases hb : β ∈ c
  · rcases h2 ha hb with rfl | rfl | ⟨k, p, q, hk, rfl | rfl⟩
    · rfl
    · simp
    · have := congrArg List.length hk
      simp only [List.length_rotate, List.length_cons, List.length_append] at this
      simp only [List.length_cons, List.length_append, List.length_reverse]
      omega
    · have := congrArg List.length hk
      simp only [List.length_rotate, List.length_cons, List.length_append] at this
      simp only [List.length_cons, List.length_append, List.length_reverse]
      omega
  · rcases h1 (Or.inl ⟨ha, hb⟩) with rfl | rfl
    · rfl
    · simp
  · rcases h1 (Or.inr ⟨hb, ha⟩) with rfl | rfl
    · rfl
    · simp
  · rw [h0 ha hb]

theorem map_length_of_switched {α β : V} {P P' : List (List V)}
    (h : List.Forall₂ (SwitchedCycle α β) P P') : P'.map List.length = P.map List.length := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp only [List.map_cons, ih, hc.length_eq']

theorem mem_symmDiff4 {L : Finset (Sym2 V)} {a b c d e : Sym2 V} :
    e ∈ symmDiff L {a, b, c, d} ↔ (e ∈ L ∧ ¬ e = a ∧ ¬ e = b ∧ ¬ e = c ∧ ¬ e = d) ∨
      (e ∉ L ∧ (e = a ∨ e = b ∨ e = c ∨ e = d)) := by
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem mem_T_cases {α β u v w : V} {e : Sym2 V}
    (he : e ∈ ({s(α, u), s(β, u), s(α, v), s(β, v)} : Finset (Sym2 V))) (hw : w ∈ e)
    (hwα : w ≠ α) (hwβ : w ≠ β) : (e = s(α, w) ∨ e = s(β, w)) ∧ (w = u ∨ w = v) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hw <;>
    rcases hw with rfl | rfl <;> simp_all

theorem deg_symmDiff_of_not_mem {L T : Finset (Sym2 V)} {w : V} (hT : ∀ e ∈ T, w ∉ e) :
    deg (symmDiff L T) w = deg L w := by
  unfold deg
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_symmDiff]
  constructor
  · rintro ⟨(⟨h1, _⟩ | ⟨h1, _⟩), hw⟩
    · exact ⟨h1, hw⟩
    · exact absurd hw (hT e h1)
  · rintro ⟨h1, hw⟩
    exact ⟨Or.inl ⟨h1, fun h => hT e h hw⟩, hw⟩

theorem deg_symmDiff_swap {L T : Finset (Sym2 V)} {w : V} {a b : Sym2 V} (ha : a ∈ T)
    (hb : b ∈ T) (haL : a ∈ L) (hbL : b ∉ L) (hwa : w ∈ a) (hwb : w ∈ b)
    (hT : ∀ e ∈ T, w ∈ e → e = a ∨ e = b) : deg (symmDiff L T) w = deg L w := by
  unfold deg
  have key : (symmDiff L T).filter (fun e => w ∈ e) =
      insert b ((L.filter (fun e => w ∈ e)).erase a) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), hw⟩
      · exact Or.inr ⟨fun h => h2 (h ▸ ha), h1, hw⟩
      · rcases hT e h1 hw with h | h
        · exact absurd (h ▸ haL) h2
        · exact Or.inl h
    · rintro (h | ⟨h1, h2, hw⟩)
      · subst h
        exact ⟨Or.inr ⟨hb, hbL⟩, hwb⟩
      · refine ⟨Or.inl ⟨h2, fun h => ?_⟩, hw⟩
        rcases hT e h hw with h' | h'
        · exact h1 h'
        · exact hbL (h' ▸ h2)
  have hmem : a ∈ L.filter (fun e => w ∈ e) := Finset.mem_filter.2 ⟨haL, hwa⟩
  have hnot : b ∉ (L.filter (fun e => w ∈ e)).erase a := fun h =>
    hbL (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1
  rw [key, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem]
  have : 0 < (L.filter (fun e => w ∈ e)).card := Finset.card_pos.2 ⟨a, hmem⟩
  omega

/-- After a switch, every vertex other than `α`, `β` keeps its leave degree. -/
theorem deg_switch {L : Finset (Sym2 V)} {α β u v w : V} (hu : InZ L α β u) (hv : InZ L α β v)
    (hwα : w ≠ α) (hwβ : w ≠ β) :
    deg (symmDiff L {s(α, u), s(β, u), s(α, v), s(β, v)}) w = deg L w := by
  by_cases hw : w = u ∨ w = v
  · have hZ : InZ L α β w := by rcases hw with rfl | rfl <;> assumption
    have haT : s(α, w) ∈ ({s(α, u), s(β, u), s(α, v), s(β, v)} : Finset (Sym2 V)) := by
      rcases hw with rfl | rfl <;> simp
    have hbT : s(β, w) ∈ ({s(α, u), s(β, u), s(α, v), s(β, v)} : Finset (Sym2 V)) := by
      rcases hw with rfl | rfl <;> simp
    rcases hZ.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact deg_symmDiff_swap haT hbT h1 h2 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
        fun e he hwe => (mem_T_cases he hwe hwα hwβ).1
    · exact deg_symmDiff_swap hbT haT h1 h2 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
        fun e he hwe => (mem_T_cases he hwe hwα hwβ).1.symm
  · exact deg_symmDiff_of_not_mem fun e he hwe => hw (mem_T_cases he hwe hwα hwβ).2

/-- **The switch as Asym uses it** (Asym Lemma 2.1, `n` odd). For `u ∈ Z(P, α, β)` the switch
with origin `u` has terminus `pairZ α β P u ∈ Z` (`≠ u`). The new packing `P'` has the same cycle
lengths in the same order, is equivalent to `P` off `{α, β}`, its leave is
`L ∆ {αu, βu, αv, βv}`, and all vertices other than `α`, `β` keep their degree. -/
theorem switch_spec [Fintype V] {α β : V} (hαβ : α ≠ β) {P : List (List V)}
    (hP : IsPacking (completeEdges V) P) {u : V} (hu : InZ (leave (completeEdges V) P) α β u) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOn {x | x ≠ α ∧ x ≠ β} P P' ∧
      InZ (leave (completeEdges V) P) α β (pairZ α β P u) ∧ pairZ α β P u ≠ u ∧
      leave (completeEdges V) P' = symmDiff (leave (completeEdges V) P)
        {s(α, u), s(β, u), s(α, pairZ α β P u), s(β, pairZ α β P u)} ∧
      ∀ w, w ≠ α → w ≠ β →
        deg (leave (completeEdges V) P') w = deg (leave (completeEdges V) P) w := by
  obtain ⟨hZ, hS⟩ := exists_switch hαβ hP
  obtain ⟨hv, hvu, -⟩ := hZ u hu
  obtain ⟨P', h1, h2, h3, h4⟩ := hS u hu
  refine ⟨P', h1, map_length_of_switched h2, h3, hv, hvu, h4, fun w hwα hwβ => ?_⟩
  rw [h4]
  exact deg_switch hu hv hwα hwβ

end SwitchApply

section PathLemmas

variable {V : Type*} [DecidableEq V]

theorem not_mem_of_mem_pe {l : List V} {e : Sym2 V} {w : V} (he : e ∈ pe l) (hw : w ∉ l) :
    w ∉ e := fun h => hw (mem_of_mem_pe he h)

/-- The only edge of a path at its first vertex. -/
theorem pe_head_eq {a b : V} {t : List V} (h : (a :: b :: t).Nodup) {e : Sym2 V}
    (he : e ∈ pe (a :: b :: t)) (ha : a ∈ e) : e = s(a, b) := by
  rw [pe_cons_cons, List.mem_cons] at he
  rcases he with rfl | he
  · rfl
  · exact absurd (mem_of_mem_pe he ha) (List.nodup_cons.1 h).1

/-- The only edge of a path at its last vertex. -/
theorem pe_last_eq {a b : V} {t : List V} (h : (t ++ [b, a]).Nodup) {e : Sym2 V}
    (he : e ∈ pe (t ++ [b, a])) (ha : a ∈ e) : e = s(b, a) := by
  have hr : (t ++ [b, a]).reverse = a :: b :: t.reverse := by simp
  have h' : (a :: b :: t.reverse).Nodup := by rw [← hr]; exact List.nodup_reverse.2 h
  have he' : e ∈ pe (a :: b :: t.reverse) := by
    rw [← hr, pe_reverse, List.mem_reverse]; exact he
  rw [pe_head_eq h' he' ha, Sym2.eq_swap]

/-- The edges of the cycle `(a, …, b)`: the path `[a, …, b]` and the closing edge `ba`. -/
theorem mem_cyc_snoc {a b : V} {t : List V} {e : Sym2 V} :
    e ∈ cyc (a :: (t ++ [b])) ↔ e ∈ pe (a :: (t ++ [b])) ∨ e = s(b, a) := by
  rw [mem_cyc, cycleEdges_cons,
    show a :: (t ++ [b] ++ [a]) = (a :: t) ++ b :: [a] by simp, pe_append]
  simp

theorem mem_cyc_snoc2 {a c b : V} {t : List V} {e : Sym2 V} :
    e ∈ cyc (a :: (t ++ [c, b])) ↔ e ∈ pe (a :: (t ++ [c, b])) ∨ e = s(b, a) := by
  have h := @mem_cyc_snoc V _ a b (t ++ [c]) e
  simpa using h

theorem deg_le_two_of_sub {L : Finset (Sym2 V)} {w : V} {a b : Sym2 V}
    (h : ∀ e ∈ L, w ∈ e → e = a ∨ e = b) : deg L w ≤ 2 := by
  unfold deg
  calc (L.filter (fun e => w ∈ e)).card ≤ ({a, b} : Finset (Sym2 V)).card :=
        Finset.card_le_card fun e he => by
          rw [Finset.mem_filter] at he
          rcases h e he.1 he.2 with rfl | rfl <;> simp
    _ ≤ 2 := Finset.card_le_two

end PathLemmas

section Props

/-! Propositional bookkeeping for the leave computations, over abstract atoms (explicit case splits). -/

theorem prop_a23_mid {L E1 E2 E3 E4 PA PB A B X : Prop} (hL : L ↔ PA ∨ PB)
    (hP : PA ↔ E1 ∨ A) (hQ : PB ↔ E3 ∨ B) (fA : A → ¬ X) (fB : B → ¬ X) (f1 : E1 → X)
    (f3 : E3 → X) (f2 : E2 → ¬ L) (f4 : E4 → ¬ L) :
    ((L ∧ ¬ E1 ∧ ¬ E2 ∧ ¬ E3 ∧ ¬ E4) ∨ (¬ L ∧ (E1 ∨ E2 ∨ E3 ∨ E4))) ↔
      ((A ∨ E2) ∨ (B ∨ E4)) := by
  constructor
  · rintro (⟨hl, h1, -, h3, -⟩ | ⟨hl, h | h | h | h⟩)
    · rcases hL.1 hl with h | h
      · rcases hP.1 h with h | h
        · exact absurd h h1
        · exact Or.inl (Or.inl h)
      · rcases hQ.1 h with h | h
        · exact absurd h h3
        · exact Or.inr (Or.inl h)
    · exact absurd (hL.2 (Or.inl (hP.2 (Or.inl h)))) hl
    · exact Or.inl (Or.inr h)
    · exact absurd (hL.2 (Or.inr (hQ.2 (Or.inl h)))) hl
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | (h | h))
    · have hl : L := hL.2 (Or.inl (hP.2 (Or.inr h)))
      exact Or.inl ⟨hl, fun h' => fA h (f1 h'), fun h' => f2 h' hl, fun h' => fA h (f3 h'),
        fun h' => f4 h' hl⟩
    · exact Or.inr ⟨f2 h, Or.inr (Or.inl h)⟩
    · have hl : L := hL.2 (Or.inr (hQ.2 (Or.inr h)))
      exact Or.inl ⟨hl, fun h' => fB h (f1 h'), fun h' => f2 h' hl, fun h' => fB h (f3 h'),
        fun h' => f4 h' hl⟩
    · exact Or.inr ⟨f4 h, Or.inr (Or.inr (Or.inr h))⟩

theorem prop_a23_right {L E1 E2 E3 E4 PA PB A B E3' E4' X : Prop} (hL : L ↔ PA ∨ PB)
    (hP : PA ↔ E1 ∨ A) (hQ : PB ↔ B ∨ E4') (fA : A → ¬ X) (f1 : E1 → X) (f2 : E2 → ¬ L)
    (f3 : E3 → ¬ L) (s3 : E3 ↔ E3') (s4 : E4 ↔ E4') (fPQ : PA → PB → False)
    (fQ : B → ¬ E4') :
    ((L ∧ ¬ E1 ∧ ¬ E2 ∧ ¬ E3 ∧ ¬ E4) ∨ (¬ L ∧ (E1 ∨ E2 ∨ E3 ∨ E4))) ↔
      ((A ∨ E2) ∨ (B ∨ E3')) := by
  constructor
  · rintro (⟨hl, h1, -, -, h4⟩ | ⟨hl, h | h | h | h⟩)
    · rcases hL.1 hl with h | h
      · rcases hP.1 h with h | h
        · exact absurd h h1
        · exact Or.inl (Or.inl h)
      · rcases hQ.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact absurd (s4.2 h) h4
    · exact absurd (hL.2 (Or.inl (hP.2 (Or.inl h)))) hl
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (s3.1 h))
    · exact absurd (hL.2 (Or.inr (hQ.2 (Or.inr (s4.1 h))))) hl
  · rintro ((h | h) | (h | h))
    · have hpa : PA := hP.2 (Or.inr h)
      have hl : L := hL.2 (Or.inl hpa)
      exact Or.inl ⟨hl, fun h' => fA h (f1 h'), fun h' => f2 h' hl, fun h' => f3 h' hl,
        fun h' => fPQ hpa (hQ.2 (Or.inr (s4.1 h')))⟩
    · exact Or.inr ⟨f2 h, Or.inr (Or.inl h)⟩
    · have hpb : PB := hQ.2 (Or.inl h)
      have hl : L := hL.2 (Or.inr hpb)
      exact Or.inl ⟨hl, fun h' => fPQ (hP.2 (Or.inl h')) hpb, fun h' => f2 h' hl,
        fun h' => f3 h' hl, fun h' => fQ h (s4.1 h')⟩
    · exact Or.inr ⟨f3 (s3.2 h), Or.inr (Or.inr (Or.inl (s3.2 h)))⟩

end Props

section A23

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Asym Lemma 2.3** (`n` odd). The leave is the path `[x0, x1, …, xl, xk]` (`k = |am| + 3`)
plus an edge-disjoint path `[x0, y1, …, yl, xk]` (`e - k = |bm| + 3`). `S` is the
`(x0, xk)`-switch with origin `x1` (it exists: `x1 ∈ Z`, using `x1 ≠ yl`), with terminus
`pairZ x0 xk P x1`. The result `P'` has the same lengths, is equivalent to `P` off `{x0, xk}`,
keeps every degree-4 vertex at degree 4, and: either the terminus is `x_{k-1} = xl`, or the
leave of `P'` is the edge-disjoint union of the `k`-cycle `(x1, …, xk)` and the `(e-k)`-cycle
`(y1, …, y_{e-k})` (terminus `y1`) or `(y0, …, y_{e-k-1})` (terminus `y_{e-k-1}`), exactly as
in the paper's proof. -/
theorem asym_2_3 {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    {x0 x1 xl xk y1 yl : V} {am bm : List V}
    (hX : (x0 :: x1 :: (am ++ [xl, xk])).Nodup) (hY : (x0 :: y1 :: (bm ++ [yl, xk])).Nodup)
    (hE : (pe (x0 :: x1 :: (am ++ [xl, xk])) ++ pe (x0 :: y1 :: (bm ++ [yl, xk]))).Nodup)
    (hL : leave (completeEdges V) P =
      (pe (x0 :: x1 :: (am ++ [xl, xk])) ++ pe (x0 :: y1 :: (bm ++ [yl, xk]))).toFinset)
    (hx1 : x1 ≠ yl) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧ EquivOn {x | x ≠ x0 ∧ x ≠ xk} P P' ∧
      leave (completeEdges V) P' = symmDiff (leave (completeEdges V) P)
        {s(x0, x1), s(xk, x1), s(x0, pairZ x0 xk P x1), s(xk, pairZ x0 xk P x1)} ∧
      (∀ w, deg (leave (completeEdges V) P) w = 4 → deg (leave (completeEdges V) P') w = 4) ∧
      (pairZ x0 xk P x1 = xl ∨
        (pairZ x0 xk P x1 = y1 ∧ leave (completeEdges V) P' =
            cyc (x1 :: (am ++ [xl, xk])) ∪ cyc (y1 :: (bm ++ [yl, xk])) ∧
          Disjoint (cyc (x1 :: (am ++ [xl, xk]))) (cyc (y1 :: (bm ++ [yl, xk])))) ∨
        (pairZ x0 xk P x1 = yl ∧ leave (completeEdges V) P' =
            cyc (x1 :: (am ++ [xl, xk])) ∪ cyc (x0 :: y1 :: (bm ++ [yl])) ∧
          Disjoint (cyc (x1 :: (am ++ [xl, xk]))) (cyc (x0 :: y1 :: (bm ++ [yl]))))) := by
  -- vertex facts
  have hx0X : x0 ∉ x1 :: (am ++ [xl, xk]) := (List.nodup_cons.1 hX).1
  have hx0Y : x0 ∉ y1 :: (bm ++ [yl, xk]) := (List.nodup_cons.1 hY).1
  have hx1X : x1 ∉ am ++ [xl, xk] := (List.nodup_cons.1 (List.nodup_cons.1 hX).2).1
  have h01 : x0 ≠ x1 := fun h => hx0X (by simp [h])
  have h0k : x0 ≠ xk := fun h => hx0X (by simp [h])
  have h0y1 : x0 ≠ y1 := fun h => hx0Y (by simp [h])
  have h1k : x1 ≠ xk := fun h => hx1X (by simp [h])
  have h1l : x1 ≠ xl := fun h => hx1X (by simp [h])
  -- edge facts
  have hD := List.disjoint_of_nodup_append hE
  have hQn := hE.of_append_right
  have hPeq : x0 :: x1 :: (am ++ [xl, xk]) = (x0 :: x1 :: am) ++ [xl, xk] := by simp
  have hQeq : x0 :: y1 :: (bm ++ [yl, xk]) = (x0 :: y1 :: bm) ++ [yl, xk] := by simp
  have hQsplit : pe (x0 :: y1 :: (bm ++ [yl, xk])) =
      pe (x0 :: y1 :: (bm ++ [yl])) ++ [s(yl, xk)] := by
    rw [show x0 :: y1 :: (bm ++ [yl, xk]) = (x0 :: y1 :: bm) ++ yl :: [xk] by simp, pe_append]
    simp
  have hmemL : ∀ e, e ∈ leave (completeEdges V) P ↔
      e ∈ pe (x0 :: x1 :: (am ++ [xl, xk])) ∨ e ∈ pe (x0 :: y1 :: (bm ++ [yl, xk])) := by
    intro e
    rw [hL, List.mem_toFinset, List.mem_append]
  have hN0 : ∀ e ∈ leave (completeEdges V) P, x0 ∈ e → e = s(x0, x1) ∨ e = s(x0, y1) := by
    intro e he hx
    rcases (hmemL e).1 he with h | h
    · exact Or.inl (pe_head_eq hX h hx)
    · exact Or.inr (pe_head_eq hY h hx)
  have hNk : ∀ e ∈ leave (completeEdges V) P, xk ∈ e → e = s(xl, xk) ∨ e = s(yl, xk) := by
    intro e he hx
    rcases (hmemL e).1 he with h | h
    · rw [hPeq] at hX h
      exact Or.inl (pe_last_eq hX h hx)
    · rw [hQeq] at hY h
      exact Or.inr (pe_last_eq hY h hx)
  have hPm : ∀ e, e ∈ pe (x0 :: x1 :: (am ++ [xl, xk])) ↔
      e = s(x0, x1) ∨ e ∈ pe (x1 :: (am ++ [xl, xk])) := by
    intro e; rw [pe_cons_cons, List.mem_cons]
  have h01L : s(x0, x1) ∈ leave (completeEdges V) P := (hmemL _).2 (Or.inl (by simp))
  have hk1L : s(xk, x1) ∉ leave (completeEdges V) P := by
    intro h
    rcases hNk _ h (Sym2.mem_mk_left _ _) with h' | h' <;> rw [Sym2.eq_iff] at h' <;>
      rcases h' with ⟨_, h⟩ | ⟨_, h⟩
    · exact h1k h
    · exact h1l h
    · exact h1k h
    · exact hx1 h
  have hZ1 : InZ (leave (completeEdges V) P) x0 xk x1 := ⟨h01.symm, h1k, Or.inl ⟨h01L, hk1L⟩⟩
  have hXn : (x1 :: (am ++ [xl, xk])).Nodup := (List.nodup_cons.1 hX).2
  obtain ⟨P', hP', hlen, heq, hZv, hvne, hL', hdeg⟩ := switch_spec h0k hP hZ1
  refine ⟨P', hP', hlen, heq, hL', ?_, ?_⟩
  · intro w hw
    have hw0 : w ≠ x0 := by
      rintro rfl
      have := deg_le_two_of_sub hN0
      omega
    have hwk : w ≠ xk := by
      rintro rfl
      have := deg_le_two_of_sub hNk
      omega
    rw [hdeg w hw0 hwk, hw]
  obtain ⟨v, hv⟩ : ∃ v, pairZ x0 xk P x1 = v := ⟨_, rfl⟩
  rw [hv] at hZv hvne hL'
  rw [hv]
  obtain ⟨_, hvk, hxor⟩ := hZv
  by_cases hvl : v = xl
  · exact Or.inl hvl
  right
  rcases hxor with ⟨h0v, hkv⟩ | ⟨hkv, h0v⟩
  · -- terminus y1
    have hvy : v = y1 := by
      rcases hN0 _ h0v (Sym2.mem_mk_left _ _) with h | h
      · exact absurd (Sym2.congr_right.1 h) hvne
      · exact Sym2.congr_right.1 h
    rw [hvy] at hkv hL'
    left
    have hQm : ∀ e, e ∈ pe (x0 :: y1 :: (bm ++ [yl, xk])) ↔
        e = s(x0, y1) ∨ e ∈ pe (y1 :: (bm ++ [yl, xk])) := by
      intro e; rw [pe_cons_cons, List.mem_cons]
    refine ⟨hvy, ?_, ?_⟩
    · rw [hL']
      ext e
      have fA : e ∈ pe (x1 :: (am ++ [xl, xk])) → x0 ∉ e := fun h => not_mem_of_mem_pe h hx0X
      have fB : e ∈ pe (y1 :: (bm ++ [yl, xk])) → x0 ∉ e := fun h => not_mem_of_mem_pe h hx0Y
      have f1 : e = s(x0, x1) → x0 ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
      have f3 : e = s(x0, y1) → x0 ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
      have f2 : e = s(xk, x1) → e ∉ leave (completeEdges V) P := by rintro rfl; exact hk1L
      have f4 : e = s(xk, y1) → e ∉ leave (completeEdges V) P := by rintro rfl; exact hkv
      rw [mem_symmDiff4, Finset.mem_union, mem_cyc_snoc2, mem_cyc_snoc2]
      exact prop_a23_mid (hmemL e) (hPm e) (hQm e) fA fB f1 f3 f2 f4
    · refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      rw [mem_cyc_snoc2] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hD ((hPm e).2 (Or.inr h1)) ((hQm e).2 (Or.inr h2))
      · exact hkv (h2 ▸ (hmemL e).2 (Or.inl ((hPm e).2 (Or.inr h1))))
      · exact hk1L (h1 ▸ (hmemL e).2 (Or.inr ((hQm e).2 (Or.inr h2))))
      · have h12 : x1 = y1 := Sym2.congr_right.1 (h1.symm.trans h2)
        exact hD ((hPm _).2 (Or.inl rfl)) ((hQm s(x0, x1)).2 (Or.inl (by rw [h12])))
  · -- terminus yl
    have hvy : v = yl := by
      rcases hNk _ hkv (Sym2.mem_mk_left _ _) with h | h <;> rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd h hvk
      · exact absurd h hvl
      · exact absurd h hvk
      · exact h
    rw [hvy] at h0v hL'
    right
    have hQm : ∀ e, e ∈ pe (x0 :: y1 :: (bm ++ [yl, xk])) ↔
        e ∈ pe (x0 :: y1 :: (bm ++ [yl])) ∨ e = s(yl, xk) := by
      intro e; rw [hQsplit, List.mem_append, List.mem_singleton]
    have hQ' : s(yl, xk) ∉ pe (x0 :: y1 :: (bm ++ [yl])) := by
      have := hQn
      rw [hQsplit] at this
      intro h
      exact List.disjoint_of_nodup_append this h (List.mem_singleton_self _)
    have hCm : ∀ e, e ∈ cyc (x0 :: y1 :: (bm ++ [yl])) ↔
        e ∈ pe (x0 :: y1 :: (bm ++ [yl])) ∨ e = s(yl, x0) := by
      intro e
      have h := @mem_cyc_snoc V _ x0 yl (y1 :: bm) e
      simpa using h
    refine ⟨hvy, ?_, ?_⟩
    · rw [hL']
      ext e
      have fA : e ∈ pe (x1 :: (am ++ [xl, xk])) → x0 ∉ e := fun h => not_mem_of_mem_pe h hx0X
      have f1 : e = s(x0, x1) → x0 ∈ e := by rintro rfl; exact Sym2.mem_mk_left _ _
      have f2 : e = s(xk, x1) → e ∉ leave (completeEdges V) P := by rintro rfl; exact hk1L
      have f3 : e = s(x0, yl) → e ∉ leave (completeEdges V) P := by rintro rfl; exact h0v
      have f3' : e = s(x0, yl) ↔ e = s(yl, x0) := by rw [Sym2.eq_swap]
      have f4' : e = s(xk, yl) ↔ e = s(yl, xk) := by rw [Sym2.eq_swap]
      have fPQ : e ∈ pe (x0 :: x1 :: (am ++ [xl, xk])) →
          e ∈ pe (x0 :: y1 :: (bm ++ [yl, xk])) → False := fun h1 h2 => hD h1 h2
      have fQ : e ∈ pe (x0 :: y1 :: (bm ++ [yl])) → ¬ e = s(yl, xk) := by
        rintro h rfl; exact hQ' h
      rw [mem_symmDiff4, Finset.mem_union, mem_cyc_snoc2, hCm]
      exact prop_a23_right (hmemL e) (hPm e) (hQm e) fA f1 f2 f3 f3' f4' fPQ fQ
    · refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      rw [mem_cyc_snoc2] at h1
      rw [hCm] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hD ((hPm e).2 (Or.inr h1)) ((hQm e).2 (Or.inl h2))
      · exact not_mem_of_mem_pe h1 hx0X (h2 ▸ Sym2.mem_mk_right _ _)
      · exact hk1L (h1 ▸ (hmemL e).2 (Or.inr ((hQm e).2 (Or.inl h2))))
      · have : x0 ∈ s(xk, x1) := h1 ▸ h2 ▸ Sym2.mem_mk_right _ _
        rw [Sym2.mem_iff] at this
        rcases this with h | h
        · exact h0k h
        · exact h01 h

end A23

end Alspach
