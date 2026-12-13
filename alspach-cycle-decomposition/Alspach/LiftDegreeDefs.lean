module

public import Alspach.LiftColour

@[expose] public section

namespace Alspach
namespace Dean

open Finset SimpleGraph


/-! ## Two edges of each colour at each vertex -/

section Degree
variable {m : ℕ} [NeZero m] {H1 : Finset (Sym2 (ZMod m))} {x p q : ℕ} [NeZero x]

/-- `H1` has two edges at each vertex (among `i ± p`, `i ± q`). -/
def Deg2 (H1 : Finset (Sym2 (ZMod m))) (p q : ℕ) : Prop :=
  ∀ i : ZMod m, (if s(i, i + (p : ZMod m)) ∈ H1 then 1 else 0) +
    (if s(i - (p : ZMod m), i) ∈ H1 then 1 else 0) +
    (if s(i, i + (q : ZMod m)) ∈ H1 then 1 else 0) +
    (if s(i - (q : ZMod m), i) ∈ H1 then 1 else 0) = 2

/-- The W-path `a, b, c, d, e` (centre `c = q`): `dc, cb ∈ H1`, `ab, de ∈ H2`. -/
structure WPath (H1 : Finset (Sym2 (ZMod m))) (p q : ℕ) : Prop where
  dc : s(0, (q : ZMod m)) ∈ H1
  cb : s((q : ZMod m), cB m q) ∈ H1
  ab : s(cA m p q, cB m q) ∉ H1
  de : s(0, (p : ZMod m)) ∉ H1

section Eval
variable (h : Hyp m x p q) (hW : WPath H1 p q)
include h

theorem hcolP_gen {i : ZMod m} (j : ℕ) (hA : i ≠ cA m p q) (h0 : i ≠ 0) :
    hcolP H1 x p q i j = if s(i, i + (p : ZMod m)) ∈ H1 then 0 else 1 := by
  unfold hcolP; rw [if_neg (fun hh => hA hh.1), if_neg (fun hh => h0 hh.1)]

theorem hcolQ_gen {i : ZMod m} (j : ℕ) (h0 : i ≠ 0) (hq : i ≠ (q : ZMod m)) :
    hcolQ H1 x q i j = if s(i, i + (q : ZMod m)) ∈ H1 then 0 else 1 := by
  unfold hcolQ; rw [if_neg (fun hh => h0 hh.1), if_neg (fun hh => hq hh.1)]

include hW

theorem hcolP_A (j : ℕ) : hcolP H1 x p q (cA m p q) j = if (j % 2 = 1 ∨ j + 1 < x) then 2 else 1 := by
  have n13 := (specials_ne h).2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold hcolP
  rw [cA_add_p h]
  by_cases hs : j % 2 = 1 ∨ j + 1 < x
  · rw [if_pos ⟨rfl, hs⟩, if_pos hs]
  · rw [if_neg (fun hh => hs hh.2), if_neg (fun hh => n13 hh.1), if_neg hW.ab, if_neg hs]

theorem hcolP_0 (j : ℕ) : hcolP H1 x p q 0 j = if ((j % 2 = 1 ∧ j + 1 < x) ∨ (j % 2 = 0 ∧ 0 < j)) then 2 else 1 := by
  have n3 := (specials_ne h).2.2.1
  unfold hcolP
  rw [zero_add, if_neg (fun hh => n3 hh.1)]
  by_cases hs : (j % 2 = 1 ∧ j + 1 < x) ∨ (j % 2 = 0 ∧ 0 < j)
  · rw [if_pos ⟨rfl, hs⟩, if_pos hs]
  · rw [if_neg (fun hh => hs hh.2), if_neg hW.de, if_neg hs]

theorem hcolQ_0 (j : ℕ) : hcolQ H1 x q 0 j = if (j % 2 = 1 ∨ j + 1 < x) then 2 else 0 := by
  have n2 := (specials_ne h).2.1
  unfold hcolQ
  rw [zero_add]
  by_cases hs : j % 2 = 1 ∨ j + 1 < x
  · rw [if_pos ⟨rfl, hs⟩, if_pos hs]
  · rw [if_neg (fun hh => hs hh.2), if_neg (fun hh => n2 hh.1), if_pos hW.dc, if_neg hs]

theorem hcolQ_q (j : ℕ) : hcolQ H1 x q (q : ZMod m) j = if ((j % 2 = 1 ∧ j + 1 < x) ∨ (j % 2 = 0 ∧ 0 < j)) then 2 else 0 := by
  have n9 := (specials_ne h).2.2.2.2.2.2.2.2.1
  unfold hcolQ
  rw [q_add_q, if_neg (fun hh => n9 hh.1)]
  by_cases hs : (j % 2 = 1 ∧ j + 1 < x) ∨ (j % 2 = 0 ∧ 0 < j)
  · rw [if_pos ⟨rfl, hs⟩, if_pos hs]
  · rw [if_neg (fun hh => hs hh.2), if_pos hW.cb, if_neg hs]

end Eval

theorem vcol_eval (h : Hyp m x p q) (j : ℕ) :
    vcol p q (q : ZMod m) j = 0 ∧
    vcol p q (0 : ZMod m) j = (if j % 2 = 0 then 0 else 1) ∧
    vcol p q (p : ZMod m) j = (if j % 2 = 0 then 2 else 1) ∧
    vcol p q (cA m p q) j = (if j % 2 = 0 then 1 else 2) ∧
    vcol p q (cB m q) j = (if j % 2 = 0 then 1 else 0) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
    n20⟩ := specials_ne h
  refine ⟨by simp [vcol], ?_, ?_, ?_, ?_⟩ <;> unfold vcol <;> split_ifs <;> simp_all

theorem vcol_other (i : ZMod m) (j : ℕ) (hC : i ≠ (q : ZMod m)) (hD : i ≠ 0)
    (hE : i ≠ (p : ZMod m)) (hA : i ≠ cA m p q) (hB : i ≠ cB m q) : vcol p q i j = 2 := by
  unfold vcol; simp [hC, hD, hE, hA, hB]

/-- The six colour tests at a vertex of column `i`, row `j`, counted for colour `k`. -/
def cnt (H1 : Finset (Sym2 (ZMod m))) (x p q : ℕ) (i : ZMod m) (j k : ℕ) : ℕ :=
    (if (if j + 1 = x then 2 else vcol p q i j) = k then 1 else 0) +
    (if (if j = 0 then 2 else vcol p q i (j - 1)) = k then 1 else 0) +
    (if hcolP H1 x p q i j = k then 1 else 0) +
    (if hcolP H1 x p q (i - (p : ZMod m)) j = k then 1 else 0) +
    (if hcolQ H1 x q i j = k then 1 else 0) +
    (if hcolQ H1 x q (i - (q : ZMod m)) j = k then 1 else 0)

section Count
variable (h : Hyp m x p q) (hdeg : Deg2 H1 p q) (hW : WPath H1 p q) {j : ℕ} (hj : j < x)
  {k : ℕ} (hk : k < 3)
include h

theorem hPb (j : ℕ) {i : ZMod m} (h1 : i ≠ cB m q) (h2 : i ≠ (p : ZMod m)) :
    hcolP H1 x p q (i - (p : ZMod m)) j = if s(i - (p : ZMod m), i) ∈ H1 then 0 else 1 := by
  rw [hcolP_gen h j (fun hh => h1 ((sub_p_eq_cA h i).1 hh))
    (fun hh => h2 (sub_eq_zero.1 hh)), sub_add_cancel]

theorem hQb (j : ℕ) {i : ZMod m} (h1 : i ≠ (q : ZMod m)) (h2 : i ≠ cB m q) :
    hcolQ H1 x q (i - (q : ZMod m)) j = if s(i - (q : ZMod m), i) ∈ H1 then 0 else 1 := by
  rw [hcolQ_gen h j (fun hh => h1 (sub_eq_zero.1 hh)) (fun hh => h2 ((sub_q_eq_q i).1 hh)),
    sub_add_cancel]


end Count
end Degree

end Dean
end Alspach
