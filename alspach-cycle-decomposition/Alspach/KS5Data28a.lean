module

public import Alspach.KS5Quint

@[expose] public section

/-!
# KS5 data: V (arXiv:1204.3709) appendix Table 28, rows r = 1..20

Partitions of `S_r` into difference quintuples for Lemma 12 when `S = {1,2,3,4,6}`.
Generated from V's tables (parsed from the paper text, no misprints found).
Each quintuple is given as a base 5-cycle `(0, a, b, c, d)`; `okL` is checked by `decide +kernel`.
-/

namespace Alspach.KS5

/-- V Table 28, `r = 1`. -/
def t28_1 : List Q5 := [(5, 12, 20, 11)]

theorem t28_1_quints {n : ℕ} [NeZero n] (h : 2 * 11 < n) : Quints n (SB 1) 1 :=
  quints_row (L := t28_1) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 2`. -/
def t28_2 : List Q5 := [(5, 13, 2, 15), (7, 16, 26, 14)]

theorem t28_2_quints {n : ℕ} [NeZero n] (h : 2 * 16 < n) : Quints n (SB 2) 2 :=
  quints_row (L := t28_2) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 3`. -/
def t28_3 : List Q5 := [(5, 12, 32, 18), (8, 18, 33, 17), (9, 20, 32, 19)]

theorem t28_3_quints {n : ℕ} [NeZero n] (h : 2 * 21 < n) : Quints n (SB 3) 3 :=
  quints_row (L := t28_3) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 4`. -/
def t28_4 : List Q5 := [(5, 12, 38, 23), (8, 17, 41, 21), (10, 23, 39, 22), (11, 23, 37, 19)]

theorem t28_4_quints {n : ℕ} [NeZero n] (h : 2 * 26 < n) : Quints n (SB 4) 4 :=
  quints_row (L := t28_4) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 5`. -/
def t28_5 : List Q5 := [(5, 16, 45, 26), (7, 16, 47, 24), (8, 24, 52, 27), (10, 23, 38, 20), (12, 26, 43, 22)]

theorem t28_5_quints {n : ℕ} [NeZero n] (h : 2 * 31 < n) : Quints n (SB 5) 5 :=
  quints_row (L := t28_5) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 6`. -/
def t28_6 : List Q5 := [(5, 18, 51, 30), (7, 19, 54, 29), (8, 17, 48, 26), (10, 21, 55, 28), (14, 29, 47, 24), (16, 33, 52, 32)]

theorem t28_6_quints {n : ℕ} [NeZero n] (h : 2 * 36 < n) : Quints n (SB 6) 6 :=
  quints_row (L := t28_6) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 7`. -/
def t28_7 : List Q5 := [(5, 15, 55, 30), (7, 19, 57, 34), (8, 22, 59, 32), (9, 28, 67, 36), (11, 31, 2, 35), (13, 28, 46, 24), (16, 33, 54, 28)]

theorem t28_7_quints {n : ℕ} [NeZero n] (h : 2 * 41 < n) : Quints n (SB 7) 7 :=
  quints_row (L := t28_7) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 8`. -/
def t28_8 : List Q5 := [(5, 22, 66, 35), (7, 19, 59, 30), (8, 32, 73, 37), (9, 20, 63, 38), (10, 25, 67, 34), (13, 32, 54, 28), (14, 30, 50, 27), (18, 39, 7, 46)]

theorem t28_8_quints {n : ℕ} [NeZero n] (h : 2 * 46 < n) : Quints n (SB 8) 8 :=
  quints_row (L := t28_8) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 9`. -/
def t28_9 : List Q5 := [(5, 18, 63, 37), (7, 21, 68, 41), (8, 18, 64, 34), (9, 25, 74, 38), (11, 28, 72, 43), (12, 35, 60, 32), (15, 33, 75, 40), (19, 40, 64, 33), (20, 42, 3, 51)]

theorem t28_9_quints {n : ℕ} [NeZero n] (h : 2 * 51 < n) : Quints n (SB 9) 9 :=
  quints_row (L := t28_9) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 10`. -/
def t28_10 : List Q5 := [(5, 21, 75, 47), (7, 22, 75, 46), (8, 25, 75, 45), (9, 23, 75, 44), (10, 23, 74, 42), (11, 29, 77, 41), (12, 31, 74, 40), (20, 45, 72, 39), (21, 44, 6, 55), (22, 46, 72, 37)]

theorem t28_10_quints {n : ℕ} [NeZero n] (h : 2 * 56 < n) : Quints n (SB 10) 10 :=
  quints_row (L := t28_10) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 11`. -/
def t28_11 : List Q5 := [(5, 22, 81, 51), (7, 23, 81, 50), (8, 26, 81, 49), (9, 24, 81, 48), (10, 29, 81, 47), (11, 25, 81, 46), (12, 32, 85, 45), (13, 35, 79, 43), (21, 48, 6, 60), (23, 49, 78, 41), (24, 49, 77, 39)]

theorem t28_11_quints {n : ℕ} [NeZero n] (h : 2 * 61 < n) : Quints n (SB 11) 11 :=
  quints_row (L := t28_11) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 12`. -/
def t28_12 : List Q5 := [(5, 23, 87, 55), (7, 24, 87, 54), (8, 27, 87, 53), (9, 25, 87, 52), (10, 30, 87, 51), (11, 26, 87, 50), (12, 33, 89, 49), (13, 27, 86, 48), (22, 45, 2, 47), (24, 54, 85, 46), (25, 52, 8, 66), (26, 54, 83, 42)]

theorem t28_12_quints {n : ℕ} [NeZero n] (h : 2 * 66 < n) : Quints n (SB 12) 12 :=
  quints_row (L := t28_12) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 13`. -/
def t28_13 : List Q5 := [(5, 24, 93, 59), (7, 25, 93, 58), (8, 28, 93, 57), (9, 26, 93, 56), (10, 31, 93, 55), (11, 27, 93, 54), (12, 34, 94, 53), (13, 28, 92, 52), (14, 37, 98, 51), (24, 49, 5, 50), (26, 57, 8, 71), (27, 57, 90, 48), (28, 57, 89, 46)]

theorem t28_13_quints {n : ℕ} [NeZero n] (h : 2 * 71 < n) : Quints n (SB 13) 13 :=
  quints_row (L := t28_13) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 14`. -/
def t28_14 : List Q5 := [(5, 25, 99, 63), (7, 26, 99, 62), (8, 29, 99, 61), (9, 27, 99, 60), (10, 32, 99, 59), (11, 28, 99, 58), (12, 35, 99, 57), (13, 37, 102, 56), (14, 29, 98, 55), (16, 41, 107, 54), (26, 53, 97, 52), (28, 58, 7, 75), (29, 62, 97, 50), (31, 63, 97, 49)]

theorem t28_14_quints {n : ℕ} [NeZero n] (h : 2 * 76 < n) : Quints n (SB 14) 14 :=
  quints_row (L := t28_14) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 15`. -/
def t28_15 : List Q5 := [(5, 26, 104, 66), (7, 27, 104, 65), (8, 30, 104, 64), (9, 28, 104, 63), (10, 33, 104, 62), (11, 29, 104, 61), (12, 36, 104, 60), (13, 38, 105, 59), (14, 30, 103, 58), (15, 32, 104, 57), (26, 53, 1, 56), (28, 63, 9, 79), (29, 65, 102, 53), (30, 62, 11, 80), (31, 64, 98, 50)]

theorem t28_15_quints {n : ℕ} [NeZero n] (h : 2 * 81 < n) : Quints n (SB 15) 15 :=
  quints_row (L := t28_15) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 16`. -/
def t28_16 : List Q5 := [(5, 27, 110, 70), (7, 28, 110, 69), (8, 31, 110, 68), (9, 29, 110, 67), (10, 34, 110, 66), (11, 30, 110, 65), (12, 37, 110, 64), (13, 39, 110, 63), (14, 32, 110, 62), (15, 42, 114, 61), (16, 33, 110, 60), (28, 58, 4, 59), (29, 67, 9, 84), (31, 67, 106, 57), (32, 66, 103, 52), (33, 68, 12, 86)]

theorem t28_16_quints {n : ℕ} [NeZero n] (h : 2 * 86 < n) : Quints n (SB 16) 16 :=
  quints_row (L := t28_16) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 17`. -/
def t28_17 : List Q5 := [(5, 28, 116, 74), (7, 29, 116, 73), (8, 32, 116, 72), (9, 30, 116, 71), (10, 35, 116, 70), (11, 31, 116, 69), (12, 38, 116, 68), (13, 40, 116, 67), (14, 33, 116, 66), (15, 43, 118, 65), (16, 33, 115, 64), (18, 47, 124, 63), (30, 63, 117, 62), (31, 69, 9, 89), (32, 71, 111, 59), (34, 70, 12, 91), (35, 72, 113, 57)]

theorem t28_17_quints {n : ℕ} [NeZero n] (h : 2 * 91 < n) : Quints n (SB 17) 17 :=
  quints_row (L := t28_17) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 18`. -/
def t28_18 : List Q5 := [(5, 27, 118, 75), (7, 28, 118, 74), (8, 31, 118, 73), (9, 29, 118, 72), (10, 34, 118, 71), (11, 30, 118, 70), (12, 37, 119, 69), (13, 39, 119, 68), (14, 41, 119, 67), (15, 33, 119, 66), (16, 44, 120, 65), (17, 46, 123, 64), (30, 68, 117, 63), (31, 70, 8, 93), (32, 72, 11, 92), (33, 74, 116, 60), (34, 69, 11, 94), (36, 73, 16, 95)]

theorem t28_18_quints {n : ℕ} [NeZero n] (h : 2 * 96 < n) : Quints n (SB 18) 18 :=
  quints_row (L := t28_18) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 19`. -/
def t28_19 : List Q5 := [(5, 28, 124, 79), (7, 29, 124, 78), (8, 32, 125, 77), (9, 34, 125, 76), (10, 31, 125, 75), (11, 37, 125, 74), (12, 39, 125, 73), (13, 33, 125, 72), (14, 42, 125, 71), (15, 44, 125, 70), (16, 35, 125, 69), (17, 47, 127, 68), (18, 49, 131, 67), (32, 74, 8, 97), (33, 76, 11, 98), (34, 73, 120, 63), (35, 76, 120, 62), (36, 76, 15, 99), (37, 75, 15, 100)]

theorem t28_19_quints {n : ℕ} [NeZero n] (h : 2 * 101 < n) : Quints n (SB 19) 19 :=
  quints_row (L := t28_19) h (by decide +kernel) (by decide +kernel)

/-- V Table 28, `r = 20`. -/
def t28_20 : List Q5 := [(5, 29, 129, 82), (7, 30, 129, 81), (8, 33, 129, 80), (9, 31, 129, 79), (10, 36, 129, 78), (11, 32, 129, 77), (12, 39, 129, 76), (13, 41, 129, 75), (14, 34, 129, 74), (15, 44, 129, 73), (16, 35, 129, 72), (17, 47, 130, 71), (18, 49, 135, 70), (32, 66, 6, 69), (33, 77, 9, 101), (35, 78, 11, 102), (36, 78, 124, 66), (37, 78, 14, 103), (38, 78, 123, 62), (39, 123, 210, 106)]

theorem t28_20_quints {n : ℕ} [NeZero n] (h : 2 * 106 < n) : Quints n (SB 20) 20 :=
  quints_row (L := t28_20) h (by decide +kernel) (by decide +kernel)

end Alspach.KS5
