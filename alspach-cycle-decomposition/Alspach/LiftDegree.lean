module

public import Alspach.LiftCount_other

@[expose] public section

namespace Alspach
namespace Dean

open Finset SimpleGraph

section Degree
variable {m : ℕ} [NeZero m] {H1 : Finset (Sym2 (ZMod m))} {x p q : ℕ} [NeZero x]
section Count
variable (h : Hyp m x p q) (hdeg : Deg2 H1 p q) (hW : WPath H1 p q) {j : ℕ} (hj : j < x)
  {k : ℕ} (hk : k < 3)
include h
include hdeg hW hj hk

theorem count_eq (i : ZMod m) :
    (if (if j + 1 = x then 2 else vcol p q i j) = k then 1 else 0) +
    (if (if j = 0 then 2 else vcol p q i (j - 1)) = k then 1 else 0) +
    (if hcolP H1 x p q i j = k then 1 else 0) +
    (if hcolP H1 x p q (i - (p : ZMod m)) j = k then 1 else 0) +
    (if hcolQ H1 x q i j = k then 1 else 0) +
    (if hcolQ H1 x q (i - (q : ZMod m)) j = k then 1 else 0) = 2 := by
  show cnt H1 x p q i j k = 2
  by_cases hC : i = (q : ZMod m)
  · subst hC; exact cnt_q h hdeg hW hj hk
  by_cases hD : i = 0
  · subst hD; exact cnt_0 h hdeg hW hj hk
  by_cases hE : i = (p : ZMod m)
  · subst hE; exact cnt_p h hdeg hW hj hk
  by_cases hA : i = cA m p q
  · subst hA; exact cnt_A h hdeg hW hj hk
  by_cases hB : i = cB m q
  · subst hB; exact cnt_B h hdeg hW hj hk
  exact cnt_other h hdeg hW hj hk i hC hD hE hA hB

end Count

theorem col_false (v : ZMod (m * x)) (t : Fin 3) :
    col H1 x p q v (t, false) = fcol H1 x p q v t := rfl

theorem col_true (v : ZMod (m * x)) (t : Fin 3) :
    col H1 x p q v (t, true) = fcol H1 x p q (v - δf m x p q t) t := rfl

theorem δf0 : δf m x p q 0 = 1 := rfl
theorem δf1 : δf m x p q 1 = ((p * x : ℕ) : ZMod (m * x)) := rfl
theorem δf2 : δf m x p q 2 = ((q * x : ℕ) : ZMod (m * x)) := rfl

theorem fcol0 (v : ZMod (m * x)) : fcol H1 x p q v 0 =
    if row m x v + 1 = x then 2 else vcol p q (colm m x v) (row m x v) := rfl
theorem fcol1 (v : ZMod (m * x)) : fcol H1 x p q v 1 = hcolP H1 x p q (colm m x v) (row m x v) :=
  rfl
theorem fcol2 (v : ZMod (m * x)) : fcol H1 x p q v 2 = hcolQ H1 x q (colm m x v) (row m x v) :=
  rfl

theorem col_pt (i : ZMod m) {j : ℕ} (hj : j < x) :
    col H1 x p q (pt m x i j) (0, false) = (if j + 1 = x then 2 else vcol p q i j) ∧
    col H1 x p q (pt m x i j) (0, true) = (if j = 0 then 2 else vcol p q i (j - 1)) ∧
    col H1 x p q (pt m x i j) (1, false) = hcolP H1 x p q i j ∧
    col H1 x p q (pt m x i j) (1, true) = hcolP H1 x p q (i - (p : ZMod m)) j ∧
    col H1 x p q (pt m x i j) (2, false) = hcolQ H1 x q i j ∧
    col H1 x p q (pt m x i j) (2, true) = hcolQ H1 x q (i - (q : ZMod m)) j := by
  have hx := x_pos (x := x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [col_false, fcol0, row_pt i hj, colm_pt i hj]
  · rw [col_true, fcol0, δf0]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [pt_pred_zero, row_pt _ (by omega), colm_pt _ (by omega)]
      simp [Nat.sub_add_cancel hx]
    · rw [pt_pred i hj0, row_pt _ (by omega), colm_pt _ (by omega)]
      simp [show j - 1 + 1 ≠ x by omega, show j ≠ 0 by omega]
  · rw [col_false, fcol1, row_pt i hj, colm_pt i hj]
  · rw [col_true, fcol1, δf1, ← pt_sub, row_pt _ hj, colm_pt _ hj]
  · rw [col_false, fcol2, row_pt i hj, colm_pt i hj]
  · rw [col_true, fcol2, δf2, ← pt_sub, row_pt _ hj, colm_pt _ hj]

theorem card_dirs_eq_two (h : Hyp m x p q) (hdeg : Deg2 H1 p q) (hW : WPath H1 p q)
    (v : ZMod (m * x)) {k : ℕ} (hk : k < 3) :
    (univ.filter (fun d => col H1 x p q v d = k)).card = 2 := by
  rw [← pt_colm_row v]
  have hj := row_lt v
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := col_pt (H1 := H1) (p := p) (q := q) (colm m x v) hj
  have key := count_eq h hdeg hW hj hk (colm m x v)
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool, c1, c2, c3, c4, c5, c6]
  omega

end Degree

end Dean
end Alspach
