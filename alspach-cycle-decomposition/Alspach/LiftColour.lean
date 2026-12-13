module

public import Alspach.LiftCoords

@[expose] public section

namespace Alspach
namespace Dean

open Finset SimpleGraph


/-! ## The five special columns -/

section Special
variable (m p q : ℕ)

/-- Column `a = 2q - p` of the W-path (centre `c = q`). -/
def cA : ZMod m := ((2 * q - p : ℕ) : ZMod m)

/-- Column `b = 2q` of the W-path. -/
def cB : ZMod m := ((2 * q : ℕ) : ZMod m)

end Special

/-! ## The colouring -/

section Colour
variable {m : ℕ} [NeZero m] (H1 : Finset (Sym2 (ZMod m))) (x p q : ℕ) [NeZero x]

/-- Rows `j, j+1` carry an "even" switch (`cd`, `ab`) at row `j`: Dean's `S1`/`S2` first families. -/
abbrev swE (j : ℕ) : Prop := j % 2 = 1 ∨ j + 1 < x

/-- Row `j` has its `cb`, `de` edges switched (Dean's second families). -/
abbrev swO (j : ℕ) : Prop := (j % 2 = 1 ∧ j + 1 < x) ∨ (j % 2 = 0 ∧ 0 < j)

/-- The colour of the vertical edge `i_j i_{j+1}` (`j + 1 < x`). -/
def vcol (i : ZMod m) (j : ℕ) : ℕ :=
  if i = (q : ZMod m) then 0
  else if j % 2 = 0 then
    (if i = 0 then 0
     else if i = cA m p q ∨ i = cB m q then 1 else 2)
  else
    (if i = cB m q then 0
     else if i = 0 ∨ i = (p : ZMod m) then 1 else 2)

/-- The colour of the horizontal edge `i_j (i+p)_j`. -/
def hcolP (i : ZMod m) (j : ℕ) : ℕ :=
  if i = cA m p q ∧ swE x j then 2
  else if i = 0 ∧ swO x j then 2
  else if s(i, i + (p : ZMod m)) ∈ H1 then 0 else 1

/-- The colour of the horizontal edge `i_j (i+q)_j`. -/
def hcolQ (i : ZMod m) (j : ℕ) : ℕ :=
  if i = 0 ∧ swE x j then 2
  else if i = (q : ZMod m) ∧ swO x j then 2
  else if s(i, i + (q : ZMod m)) ∈ H1 then 0 else 1

/-- The colour of the edge from `v` in the forward direction `t`. -/
def fcol (v : ZMod (m * x)) (t : Fin 3) : ℕ :=
  ![if row m x v + 1 = x then 2 else vcol p q (colm m x v) (row m x v),
    hcolP H1 x p q (colm m x v) (row m x v),
    hcolQ H1 x q (colm m x v) (row m x v)] t

/-- The colour of the edge from `v` in direction `d`. -/
def col (v : ZMod (m * x)) (d : Fin 3 × Bool) : ℕ :=
  if d.2 then fcol H1 x p q (v - δf m x p q d.1) d.1 else fcol H1 x p q v d.1

/-- The colour classes. -/
def E (k : ℕ) : Finset (Sym2 (ZMod (m * x))) :=
  ((univ : Finset (ZMod (m * x) × (Fin 3 × Bool))).filter
      (fun a => col H1 x p q a.1 a.2 = k)).image (fun a => s(a.1, a.1 + δ m x p q a.2))

/-- The colour-class graphs. -/
def G (k : ℕ) : SimpleGraph (ZMod (m * x)) := fromEdgeSet (E H1 x p q k : Set (Sym2 (ZMod (m * x))))

variable {H1 x p q}

theorem col_opp (v : ZMod (m * x)) (d : Fin 3 × Bool) :
    col H1 x p q (v + δ m x p q d) (opp d) = col H1 x p q v d := by
  obtain ⟨t, b⟩ := d
  cases b <;> simp [col, δ, opp, sub_eq_add_neg]

theorem col_lt (v : ZMod (m * x)) (d : Fin 3 × Bool) : col H1 x p q v d < 3 := by
  have hv : ∀ i j, vcol (m := m) p q i j < 3 := by
    intro i j; unfold vcol; split_ifs <;> omega
  have hp : ∀ i j, hcolP H1 x p q i j < 3 := by
    intro i j; unfold hcolP; split_ifs <;> omega
  have hq : ∀ i j, hcolQ H1 x q i j < 3 := by
    intro i j; unfold hcolQ; split_ifs <;> omega
  have hf : ∀ w t, fcol H1 x p q w t < 3 := by
    intro w t
    fin_cases t <;> simp only [fcol, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
    · split_ifs
      · omega
      · exact hv _ _
    · exact hp _ _
    · exact hq _ _
  unfold col; split_ifs <;> exact hf _ _

variable (h : Hyp m x p q)
include h

theorem mem_E {v w : ZMod (m * x)} {k : ℕ} :
    s(v, w) ∈ E H1 x p q k ↔ ∃ d, col H1 x p q v d = k ∧ w = v + δ m x p q d := by
  unfold E
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, d0⟩, hu, he⟩
    rw [Finset.mem_filter] at hu
    dsimp only at hu he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨d0, by rw [← h1]; exact hu.2, by rw [← h2, h1]⟩
    · refine ⟨opp d0, ?_, ?_⟩
      · rw [← h2, col_opp]; exact hu.2
      · rw [δ_opp, ← h1, ← h2]; ring
  · rintro ⟨d, hd, rfl⟩
    exact ⟨(v, d), Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩

theorem not_isDiag_E {k : ℕ} : ∀ e ∈ E H1 x p q k, ¬ e.IsDiag := by
  intro e he
  unfold E at he
  obtain ⟨⟨v, d⟩, -, rfl⟩ := Finset.mem_image.1 he
  rw [Sym2.mk_isDiag_iff]
  intro h0
  apply δ_ne_zero h d
  linear_combination -h0

theorem G_adj {k : ℕ} {v w : ZMod (m * x)} :
    (G H1 x p q k).Adj v w ↔ s(v, w) ∈ E H1 x p q k := by
  rw [G, fromEdgeSet_adj]
  constructor
  · exact fun h => h.1
  · intro he
    refine ⟨he, fun hvw => not_isDiag_E h _ he ?_⟩
    rw [hvw]; exact Sym2.mk_isDiag_iff.2 rfl

theorem adj_of_col {k : ℕ} {v : ZMod (m * x)} {d : Fin 3 × Bool} (hc : col H1 x p q v d = k) :
    (G H1 x p q k).Adj v (v + δ m x p q d) :=
  (G_adj h).2 ((mem_E h).2 ⟨d, hc, rfl⟩)

/-- Forward edges: `fcol v t = k` joins `v` and `v + δf t` in class `k`. -/
theorem reach_of_fcol {k : ℕ} {v : ZMod (m * x)} {t : Fin 3} (hc : fcol H1 x p q v t = k) :
    (G H1 x p q k).Reachable v (v + δf m x p q t) :=
  (adj_of_col h (d := (t, false)) (by simpa [col] using hc)).reachable

theorem neighbors_eq (v : ZMod (m * x)) (k : ℕ) :
    univ.filter (fun w => s(v, w) ∈ E H1 x p q k) =
      (univ.filter (fun d => col H1 x p q v d = k)).image (fun d => v + δ m x p q d) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_E h]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩

theorem card_neighbors (v : ZMod (m * x)) (k : ℕ) :
    (univ.filter (fun w => s(v, w) ∈ E H1 x p q k)).card =
      (univ.filter (fun d => col H1 x p q v d = k)).card := by
  rw [neighbors_eq h, Finset.card_image_of_injective]
  intro d d' hdd
  exact δ_injective h (add_left_cancel hdd)

theorem disjoint_E {k k' : ℕ} (hkk : k ≠ k') : Disjoint (E H1 x p q k) (E H1 x p q k') := by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold E at he
  obtain ⟨⟨v, d⟩, hv, rfl⟩ := Finset.mem_image.1 he
  rw [Finset.mem_filter] at hv
  obtain ⟨d', hd', hw⟩ := (mem_E h).1 he'
  have := δ_injective h (add_left_cancel hw)
  subst this
  exact hkk (hv.2.symm.trans hd')

theorem E_union : circulant (m * x) {1, p * x, q * x} =
    E H1 x p q 0 ∪ E H1 x p q 1 ∪ E H1 x p q 2 := by
  ext e
  simp only [Finset.mem_union]
  constructor
  · intro he
    obtain ⟨-, y, s, hs, rfl⟩ := mem_circulant.1 he
    have key : ∃ t : Fin 3, ((s : ℕ) : ZMod (m * x)) = δf m x p q t := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨0, by simp [δf]⟩
      · exact ⟨1, by simp [δf]⟩
      · exact ⟨2, by simp [δf]⟩
    obtain ⟨t, ht⟩ := key
    have hmem : s(y, y + (s : ZMod (m * x))) ∈ E H1 x p q (col H1 x p q y (t, false)) := by
      rw [mem_E h]; exact ⟨(t, false), rfl, by simp [δ, ht]⟩
    have hlt := col_lt (H1 := H1) (p := p) (q := q) y (t, false)
    interval_cases hk : col H1 x p q y (t, false)
    · exact Or.inl (Or.inl hmem)
    · exact Or.inl (Or.inr hmem)
    · exact Or.inr hmem
  · intro he
    have he' : ∃ k, e ∈ E H1 x p q k := by
      rcases he with (he | he) | he <;> exact ⟨_, he⟩
    obtain ⟨k, hk⟩ := he'
    have hnd := not_isDiag_E h e hk
    unfold E at hk
    obtain ⟨⟨v, t, b⟩, -, rfl⟩ := Finset.mem_image.1 hk
    rw [mem_circulant]
    refine ⟨hnd, ?_⟩
    have hS : ∀ t : Fin 3, ∃ s ∈ ({1, p * x, q * x} : Finset ℕ),
        δf m x p q t = ((s : ℕ) : ZMod (m * x)) := by
      intro t
      fin_cases t
      · exact ⟨1, by simp, by simp [δf]⟩
      · exact ⟨p * x, by simp, by simp [δf]⟩
      · exact ⟨q * x, by simp, by simp [δf]⟩
    obtain ⟨s, hs, hst⟩ := hS t
    cases b
    · exact ⟨v, s, hs, by simp [δ, hst]⟩
    · refine ⟨v - (s : ZMod (m * x)), s, hs, ?_⟩
      simp only [δ, if_true, hst]
      rw [Sym2.eq_swap]; congr 1 <;> ring

end Colour

/-! ## Facts about the special columns -/

section SpecialFacts
variable {m p q x : ℕ} [NeZero m] [NeZero x]

theorem ne_cast {a b : ℕ} (ha : a < m) (hb : b < m) (hab : a ≠ b) :
    (a : ZMod m) ≠ (b : ZMod m) := fun h => hab (eq_of_natCast_eq ha hb h)

/-- The five special columns `0, p, q, 2q - p, 2q` are pairwise distinct. -/
theorem specials_ne (h : Hyp m x p q) :
    (0 : ZMod m) ≠ p ∧ (0 : ZMod m) ≠ q ∧ (0 : ZMod m) ≠ cA m p q ∧ (0 : ZMod m) ≠ cB m q ∧
    (p : ZMod m) ≠ 0 ∧ (p : ZMod m) ≠ q ∧ (p : ZMod m) ≠ cA m p q ∧ (p : ZMod m) ≠ cB m q ∧
    (q : ZMod m) ≠ 0 ∧ (q : ZMod m) ≠ p ∧ (q : ZMod m) ≠ cA m p q ∧ (q : ZMod m) ≠ cB m q ∧
    cA m p q ≠ 0 ∧ cA m p q ≠ p ∧ cA m p q ≠ q ∧ cA m p q ≠ cB m q ∧
    cB m q ≠ 0 ∧ cB m q ≠ p ∧ cB m q ≠ q ∧ cB m q ≠ cA m p q := by
  obtain ⟨hp, hpq, hqm, -⟩ := h
  have h0 : (0 : ZMod m) = ((0 : ℕ) : ZMod m) := Nat.cast_zero.symm
  have n : ∀ a b : ℕ, a < m → b < m → a ≠ b → (a : ZMod m) ≠ b := fun a b => ne_cast
  unfold cA cB
  rw [h0]
  refine ⟨n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_,
    n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_,
    n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_,
    n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_, n _ _ ?_ ?_ ?_⟩ <;> omega

theorem cA_add_p (h : Hyp m x p q) : cA m p q + (p : ZMod m) = cB m q := by
  unfold cA cB
  rw [← Nat.cast_add, Nat.sub_add_cancel (by have := h.p_lt_q; omega)]

theorem q_add_q : (q : ZMod m) + (q : ZMod m) = cB m q := by
  unfold cB; push_cast; ring

theorem cB_sub_q : cB m q - (q : ZMod m) = (q : ZMod m) := by
  rw [← q_add_q]; ring

theorem cB_sub_p (h : Hyp m x p q) : cB m q - (p : ZMod m) = cA m p q := by
  rw [← cA_add_p h]; ring

theorem sub_p_eq_cA (h : Hyp m x p q) (i : ZMod m) :
    i - (p : ZMod m) = cA m p q ↔ i = cB m q := by
  rw [sub_eq_iff_eq_add, cA_add_p h]

theorem sub_q_eq_q (i : ZMod m) : i - (q : ZMod m) = (q : ZMod m) ↔ i = cB m q := by
  rw [sub_eq_iff_eq_add, q_add_q]

end SpecialFacts

end Dean
end Alspach
