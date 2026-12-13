module

public import Alspach.KS5Quint

@[expose] public section

/-!
# KS5 data: V (arXiv:1204.3709) appendix Table 30, rows r = 2..12

Partitions of `S_r` into difference quintuples for Lemma 12 when `S = {1,...,7}`.
Generated from V's tables (parsed from the paper text, no misprints found).
Each quintuple is given as a base 5-cycle `(0, a, b, c, d)`; `okL` is checked by `decide +kernel`.
-/

namespace Alspach.KS5

/-- V Table 30, `r = 2`. -/
def t30_2 : List Q5 := [(8, 19, 32, 18), (9, 19, 31, 16)]

theorem t30_2_quints {n : ℕ} [NeZero n] (h : 2 * 18 < n) : Quints n (SD 2) 2 :=
  quints_row (L := t30_2) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 3`. -/
def t30_3 : List Q5 := [(8, 19, 5, 23), (9, 19, 3, 20), (12, 25, 40, 21)]

theorem t30_3_quints {n : ℕ} [NeZero n] (h : 2 * 23 < n) : Quints n (SD 3) 3 :=
  quints_row (L := t30_3) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 4`. -/
def t30_4 : List Q5 := [(8, 21, 1, 24), (9, 20, 4, 25), (10, 22, 37, 19), (14, 31, 53, 27)]

theorem t30_4_quints {n : ℕ} [NeZero n] (h : 2 * 28 < n) : Quints n (SD 4) 4 :=
  quints_row (L := t30_4) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 5`. -/
def t30_5 : List Q5 := [(8, 24, 3, 31), (9, 20, 47, 24), (10, 24, 4, 30), (12, 25, 40, 22), (17, 36, 61, 32)]

theorem t30_5_quints {n : ℕ} [NeZero n] (h : 2 * 33 < n) : Quints n (SD 5) 5 :=
  quints_row (L := t30_5) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 6`. -/
def t30_6 : List Q5 := [(8, 19, 49, 27), (9, 21, 53, 28), (10, 28, 5, 34), (13, 28, 2, 35), (14, 31, 7, 38), (16, 35, 15, 36)]

theorem t30_6_quints {n : ℕ} [NeZero n] (h : 2 * 38 < n) : Quints n (SD 6) 6 :=
  quints_row (L := t30_6) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 7`. -/
def t30_7 : List Q5 := [(8, 18, 56, 29), (9, 21, 54, 28), (11, 30, 6, 43), (13, 29, 6, 41), (14, 36, 4, 40), (15, 35, 56, 31), (17, 35, 5, 39)]

theorem t30_7_quints {n : ℕ} [NeZero n] (h : 2 * 43 < n) : Quints n (SD 7) 7 :=
  quints_row (L := t30_7) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 8`. -/
def t30_8 : List Q5 := [(8, 28, 66, 34), (9, 31, 6, 47), (10, 21, 56, 30), (12, 30, 3, 46), (13, 36, 3, 45), (14, 33, 73, 37), (15, 36, 60, 31), (16, 33, 5, 44)]

theorem t30_8_quints {n : ℕ} [NeZero n] (h : 2 * 48 < n) : Quints n (SD 8) 8 :=
  quints_row (L := t30_8) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 9`. -/
def t30_9 : List Q5 := [(8, 26, 71, 39), (9, 21, 65, 35), (10, 29, 71, 38), (11, 37, 3, 49), (13, 33, 81, 41), (14, 36, 60, 31), (15, 31, 3, 50), (17, 38, 63, 36), (23, 60, 103, 52)]

theorem t30_9_quints {n : ℕ} [NeZero n] (h : 2 * 53 < n) : Quints n (SD 9) 9 :=
  quints_row (L := t30_9) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 10`. -/
def t30_10 : List Q5 := [(8, 54, 9, 56), (9, 22, 74, 44), (10, 24, 73, 38), (11, 37, 4, 43), (12, 28, 76, 40), (15, 35, 63, 34), (17, 39, 8, 58), (18, 42, 69, 37), (19, 44, 2, 55), (21, 44, 3, 54)]

theorem t30_10_quints {n : ℕ} [NeZero n] (h : 2 * 58 < n) : Quints n (SD 10) 10 :=
  quints_row (L := t30_10) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 11`. -/
def t30_11 : List Q5 := [(8, 23, 80, 42), (9, 31, 82, 45), (10, 33, 87, 44), (11, 39, 7, 63), (12, 31, 81, 48), (13, 37, 90, 49), (14, 34, 3, 61), (16, 46, 7, 47), (17, 43, 8, 60), (18, 43, 70, 36), (21, 50, 4, 59)]

theorem t30_11_quints {n : ℕ} [NeZero n] (h : 2 * 63 < n) : Quints n (SD 11) 11 :=
  quints_row (L := t30_11) h (by decide +kernel) (by decide +kernel)

/-- V Table 30, `r = 12`. -/
def t30_12 : List Q5 := [(8, 19, 75, 38), (9, 22, 77, 41), (10, 28, 88, 49), (12, 43, 8, 48), (14, 30, 93, 51), (15, 40, 67, 34), (17, 74, 132, 67), (19, 39, 93, 47), (21, 44, 103, 53), (22, 46, 2, 64), (26, 56, 88, 45), (28, 57, 5, 66)]

theorem t30_12_quints {n : ℕ} [NeZero n] (h : 2 * 68 < n) : Quints n (SD 12) 12 :=
  quints_row (L := t30_12) h (by decide +kernel) (by decide +kernel)

end Alspach.KS5
