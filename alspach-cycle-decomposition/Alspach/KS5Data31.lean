module

public import Alspach.KS5Quint

@[expose] public section

/-!
# KS5 data: V (arXiv:1204.3709) appendix Table 31, rows r = 3..14

Partitions of `S_r` into difference quintuples for Lemma 12 when `S = {1,...,8}`.
Generated from V's tables (parsed from the paper text, no misprints found).
Each quintuple is given as a base 5-cycle `(0, a, b, c, d)`; `okL` is checked by `decide +kernel`.
-/

namespace Alspach.KS5

/-- V Table 31, `r = 3`. -/
def t31_3 : List Q5 := [(9, 22, 37, 21), (10, 24, 41, 23), (11, 23, 42, 22)]

theorem t31_3_quints {n : ℕ} [NeZero n] (h : 2 * 24 < n) : Quints n (SE 3) 3 :=
  quints_row (L := t31_3) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 4`. -/
def t31_4 : List Q5 := [(9, 21, 38, 20), (10, 25, 41, 22), (11, 32, 55, 28), (13, 27, 51, 26)]

theorem t31_4_quints {n : ℕ} [NeZero n] (h : 2 * 29 < n) : Quints n (SE 4) 4 :=
  quints_row (L := t31_4) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 5`. -/
def t31_5 : List Q5 := [(9, 25, 5, 30), (10, 24, 3, 32), (11, 29, 48, 26), (12, 29, 6, 34), (13, 28, 4, 31)]

theorem t31_5_quints {n : ℕ} [NeZero n] (h : 2 * 34 < n) : Quints n (SE 5) 5 :=
  quints_row (L := t31_5) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 6`. -/
def t31_6 : List Q5 := [(9, 25, 59, 30), (10, 21, 49, 26), (12, 29, 49, 27), (13, 32, 7, 39), (14, 29, 5, 36), (18, 39, 72, 37)]

theorem t31_6_quints {n : ℕ} [NeZero n] (h : 2 * 39 < n) : Quints n (SE 6) 6 :=
  quints_row (L := t31_6) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 7`. -/
def t31_7 : List Q5 := [(9, 19, 55, 31), (11, 29, 52, 27), (12, 33, 4, 41), (13, 33, 5, 43), (14, 29, 3, 33), (16, 33, 1, 40), (19, 41, 7, 42)]

theorem t31_7_quints {n : ℕ} [NeZero n] (h : 2 * 44 < n) : Quints n (SE 7) 7 :=
  quints_row (L := t31_7) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 8`. -/
def t31_8 : List Q5 := [(9, 22, 65, 38), (10, 33, 72, 37), (11, 32, 1, 33), (12, 27, 1, 45), (14, 34, 5, 46), (16, 33, 58, 30), (18, 42, 6, 48), (19, 41, 7, 47)]

theorem t31_8_quints {n : ℕ} [NeZero n] (h : 2 * 49 < n) : Quints n (SE 8) 8 :=
  quints_row (L := t31_8) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 9`. -/
def t31_9 : List Q5 := [(9, 55, 104, 54), (10, 33, 59, 30), (11, 24, 71, 38), (12, 37, 6, 51), (14, 29, 77, 42), (16, 33, 5, 39), (18, 37, 81, 41), (20, 41, 68, 36), (22, 46, 9, 52)]

theorem t31_9_quints {n : ℕ} [NeZero n] (h : 2 * 54 < n) : Quints n (SE 9) 9 :=
  quints_row (L := t31_9) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 10`. -/
def t31_10 : List Q5 := [(9, 36, 6, 41), (10, 35, 89, 46), (11, 24, 73, 37), (12, 26, 76, 44), (15, 35, 83, 45), (16, 44, 73, 40), (17, 36, 2, 55), (18, 39, 8, 59), (22, 48, 9, 56), (23, 47, 5, 57)]

theorem t31_10_quints {n : ℕ} [NeZero n] (h : 2 * 59 < n) : Quints n (SE 10) 10 :=
  quints_row (L := t31_10) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 11`. -/
def t31_11 : List Q5 := [(9, 28, 80, 43), (10, 41, 7, 60), (11, 35, 89, 45), (12, 25, 81, 48), (14, 44, 95, 49), (15, 37, 5, 63), (16, 41, 5, 62), (17, 38, 97, 50), (18, 45, 80, 42), (20, 46, 6, 61), (23, 51, 80, 41)]

theorem t31_11_quints {n : ℕ} [NeZero n] (h : 2 * 64 < n) : Quints n (SE 11) 11 :=
  quints_row (L := t31_11) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 12`. -/
def t31_12 : List Q5 := [(9, 21, 85, 43), (10, 35, 92, 52), (11, 35, 98, 54), (13, 34, 93, 47), (14, 36, 94, 49), (15, 43, 99, 51), (16, 45, 6, 67), (17, 52, 11, 66), (18, 45, 75, 38), (19, 39, 70, 36), (23, 56, 3, 65), (26, 58, 8, 68)]

theorem t31_12_quints {n : ℕ} [NeZero n] (h : 2 * 69 < n) : Quints n (SE 12) 12 :=
  quints_row (L := t31_12) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 13`. -/
def t31_13 : List Q5 := [(9, 24, 87, 46), (10, 32, 90, 48), (11, 41, 3, 70), (12, 37, 98, 51), (13, 30, 94, 49), (14, 34, 96, 52), (16, 43, 76, 39), (18, 46, 6, 71), (19, 48, 116, 59), (21, 44, 110, 56), (24, 56, 3, 72), (26, 57, 93, 50), (34, 69, 14, 74)]

theorem t31_13_quints {n : ℕ} [NeZero n] (h : 2 * 74 < n) : Quints n (SE 13) 13 :=
  quints_row (L := t31_13) h (by decide +kernel) (by decide +kernel)

/-- V Table 31, `r = 14`. -/
def t31_14 : List Q5 := [(9, 31, 103, 61), (10, 22, 91, 47), (11, 38, 112, 62), (13, 28, 92, 49), (14, 39, 106, 60), (16, 35, 105, 57), (17, 51, 10, 75), (18, 39, 110, 56), (20, 55, 92, 52), (23, 59, 97, 58), (24, 53, 8, 76), (26, 59, 4, 63), (28, 59, 6, 79), (30, 62, 11, 77)]

theorem t31_14_quints {n : ℕ} [NeZero n] (h : 2 * 79 < n) : Quints n (SE 14) 14 :=
  quints_row (L := t31_14) h (by decide +kernel) (by decide +kernel)

end Alspach.KS5
