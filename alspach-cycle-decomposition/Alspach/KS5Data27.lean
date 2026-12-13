module

public import Alspach.KS5Quint

@[expose] public section

/-!
# KS5 data: V (arXiv:1204.3709) appendix Table 27, rows r = 1..6

Partitions of `S_r` into difference quintuples for Lemma 12 when `S = {1,2,3,4}`.
Generated from V's tables (parsed from the paper text, no misprints found).
Each quintuple is given as a base 5-cycle `(0, a, b, c, d)`; `okL` is checked by `decide +kernel`.
-/

namespace Alspach.KS5

/-- V Table 27, `r = 1`. -/
def t27_1 : List Q5 := [(5, 11, 18, 10)]

theorem t27_1_quints {n : ℕ} [NeZero n] (h : 2 * 10 < n) : Quints n (SA 1) 1 :=
  quints_row (L := t27_1) h (by decide +kernel) (by decide +kernel)

/-- V Table 27, `r = 2`. -/
def t27_2 : List Q5 := [(5, 12, 20, 11), (6, 16, 28, 15)]

theorem t27_2_quints {n : ℕ} [NeZero n] (h : 2 * 15 < n) : Quints n (SA 2) 2 :=
  quints_row (L := t27_2) h (by decide +kernel) (by decide +kernel)

/-- V Table 27, `r = 3`. -/
def t27_3 : List Q5 := [(5, 13, 2, 18), (6, 15, 27, 14), (7, 17, 2, 19)]

theorem t27_3_quints {n : ℕ} [NeZero n] (h : 2 * 20 < n) : Quints n (SA 3) 3 :=
  quints_row (L := t27_3) h (by decide +kernel) (by decide +kernel)

/-- V Table 27, `r = 4`. -/
def t27_4 : List Q5 := [(5, 16, 3, 24), (6, 14, 36, 19), (7, 21, 3, 23), (9, 19, 31, 16)]

theorem t27_4_quints {n : ℕ} [NeZero n] (h : 2 * 25 < n) : Quints n (SA 4) 4 :=
  quints_row (L := t27_4) h (by decide +kernel) (by decide +kernel)

/-- V Table 27, `r = 5`. -/
def t27_5 : List Q5 := [(5, 18, 45, 23), (6, 20, 5, 21), (7, 15, 39, 20), (9, 20, 3, 28), (10, 22, 4, 30)]

theorem t27_5_quints {n : ℕ} [NeZero n] (h : 2 * 30 < n) : Quints n (SA 5) 5 :=
  quints_row (L := t27_5) h (by decide +kernel) (by decide +kernel)

/-- V Table 27, `r = 6`. -/
def t27_6 : List Q5 := [(5, 11, 43, 22), (7, 15, 43, 23), (9, 21, 2, 33), (10, 24, 53, 27), (11, 26, 42, 24), (13, 30, 5, 35)]

theorem t27_6_quints {n : ℕ} [NeZero n] (h : 2 * 35 < n) : Quints n (SA 6) 6 :=
  quints_row (L := t27_6) h (by decide +kernel) (by decide +kernel)

end Alspach.KS5
