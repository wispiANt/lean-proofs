module

public import Alspach.Sof7

@[expose] public section

/-!
# Strip S7: Table 15 base entries, certificates used for Lemma 71, and two additional computer-found cases

Every entry is kernel-checked (`checkCover`, SofCheck). Where a distinguished `k`-cycle is required,
it is listed first and checked with `WinIn k 0 10`.
-/

namespace Alspach.JFW.Sof7

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofGlue

/-- V Table 15: `J1 → 3, 4`. -/
def j1_1_1_0 : List (List ℕ) := [[0, 6, 3, 4], [0, 5, 7]]
theorem j1_1_1_0_dec : IsDecomp (edges .s7 1) j1_1_1_0 := isDecomp_strip (by decide +kernel)
theorem j1_1_1_0_len : j1_1_1_0.map List.length = [4, 3] := rfl

/-- V Table 15: `J2 → 4, 52`. -/
def j2_0_1_2 : List (List ℕ) := [[0, 5, 7, 4], [0, 6, 8, 1, 7], [3, 4, 5, 1, 6]]
theorem j2_0_1_2_dec : IsDecomp (edges .s7 2) j2_0_1_2 := isDecomp_strip (by decide +kernel)
theorem j2_0_1_2_len : j2_0_1_2.map List.length = [4, 5, 5] := rfl

/-- V Table 15: `J2 → 33, 5`. -/
def j2_3_0_1 : List (List ℕ) := [[0, 7, 4], [1, 6, 8], [0, 6, 3, 4, 5], [5, 1, 7]]
theorem j2_3_0_1_dec : IsDecomp (edges .s7 2) j2_3_0_1 := isDecomp_strip (by decide +kernel)
theorem j2_3_0_1_len : j2_3_0_1.map List.length = [3, 3, 5, 3] := rfl

/-- V Table 15: `J3 → 44, 5`. -/
def j3_0_4_1 : List (List ℕ) := [[0, 6, 3, 4], [1, 6, 8, 5], [1, 7, 9, 2, 8], [0, 5, 4, 7], [5, 6, 2, 7]]
theorem j3_0_4_1_dec : IsDecomp (edges .s7 3) j3_0_4_1 := isDecomp_strip (by decide +kernel)
theorem j3_0_4_1_len : j3_0_4_1.map List.length = [4, 4, 5, 4, 4] := rfl

/-- V Table 15: `J3 → 32, 53`. -/
def j3_2_0_3 : List (List ℕ) := [[0, 5, 6, 3, 4], [0, 6, 1, 5, 7], [1, 7, 4, 5, 8], [6, 2, 8], [2, 7, 9]]
theorem j3_2_0_3_dec : IsDecomp (edges .s7 3) j3_2_0_3 := isDecomp_strip (by decide +kernel)
theorem j3_2_0_3_len : j3_2_0_3.map List.length = [5, 5, 5, 3, 3] := rfl

/-- V Table 15: `J4 → 47`. -/
def j4_0_7_0 : List (List ℕ) := [[0, 7, 3, 4], [0, 6, 1, 5], [3, 10, 8, 6], [2, 8, 3, 9], [5, 8, 1, 7], [4, 5, 6, 7], [2, 7, 9, 6]]
theorem j4_0_7_0_dec : IsDecomp (edges .s7 4) j4_0_7_0 := isDecomp_strip (by decide +kernel)
theorem j4_0_7_0_len : j4_0_7_0.map List.length = [4, 4, 4, 4, 4, 4, 4] := rfl

/-- V Table 15: `J4 → 3, 55`. -/
def j4_1_0_5 : List (List ℕ) := [[0, 7, 9, 3, 4], [5, 0, 6, 3, 7], [1, 7, 2, 6, 8], [1, 6, 7, 4, 5], [2, 8, 5, 6, 9], [3, 8, 10]]
theorem j4_1_0_5_dec : IsDecomp (edges .s7 4) j4_1_0_5 := isDecomp_strip (by decide +kernel)
theorem j4_1_0_5_len : j4_1_0_5.map List.length = [5, 5, 5, 5, 5, 3] := rfl

/-- V Table 15: `J5 → 57`. -/
def j5_0_0_7 : List (List ℕ) := [[0, 7, 9, 3, 4], [5, 0, 6, 3, 7], [1, 7, 4, 8, 5], [1, 6, 2, 7, 8], [6, 7, 10, 3, 8], [2, 8, 10, 4, 9], [4, 11, 9, 6, 5]]
theorem j5_0_0_7_dec : IsDecomp (edges .s7 5) j5_0_0_7 := isDecomp_strip (by decide +kernel)
theorem j5_0_0_7_len : j5_0_0_7.map List.length = [5, 5, 5, 5, 5, 5, 5] := rfl

/-- V Table 15: `J6 → 314`. -/
def j6_14_0_0 : List (List ℕ) := [[0, 7, 4], [0, 6, 5], [1, 8, 5], [2, 9, 6], [1, 7, 6], [3, 8, 6], [3, 9, 4], [5, 9, 7], [2, 8, 7], [3, 10, 7], [5, 10, 12], [8, 4, 10], [9, 8, 11], [4, 11, 5]]
theorem j6_14_0_0_dec : IsDecomp (edges .s7 6) j6_14_0_0 := isDecomp_strip (by decide +kernel)
theorem j6_14_0_0_len : j6_14_0_0.map List.length = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := rfl

/-- V Table 15: `J9 → 321`. -/
def j9_21_0_0 : List (List ℕ) := [[0, 7, 4], [0, 6, 5], [1, 6, 8], [2, 8, 7], [2, 9, 6], [3, 8, 4], [3, 7, 6], [3, 9, 10], [4, 9, 11], [5, 1, 7], [4, 10, 5], [5, 11, 12], [7, 12, 9], [7, 14, 11], [6, 11, 13], [7, 13, 10], [5, 9, 8], [8, 11, 10], [8, 13, 15], [10, 6, 12], [12, 8, 14]]
theorem j9_21_0_0_dec : IsDecomp (edges .s7 9) j9_21_0_0 := isDecomp_strip (by decide +kernel)
theorem j9_21_0_0_len : j9_21_0_0.map List.length = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := rfl

/-- Additional computer-found certificate, not in V: `J4 → 38, 4`. -/
def j4_8_1_0 : List (List ℕ) := [[3, 8, 10], [2, 6, 8], [1, 5, 8], [2, 7, 9], [3, 6, 9], [1, 6, 7], [0, 5, 6], [0, 4, 7], [3, 4, 5, 7]]
theorem j4_8_1_0_dec : IsDecomp (edges .s7 4) j4_8_1_0 := isDecomp_strip (by decide +kernel)
theorem j4_8_1_0_len : j4_8_1_0.map List.length = [3, 3, 3, 3, 3, 3, 3, 3, 4] := rfl

/-- Additional computer-found certificate, not in V: `J5 → 310, 5`. -/
def j5_10_0_1 : List (List ℕ) := [[4, 9, 11], [2, 7, 9], [3, 6, 9], [2, 6, 8], [3, 4, 10], [3, 7, 8], [1, 5, 7, 10, 8], [1, 6, 7], [0, 5, 6], [0, 4, 7], [4, 5, 8]]
theorem j5_10_0_1_dec : IsDecomp (edges .s7 5) j5_10_0_1 := isDecomp_strip (by decide +kernel)
theorem j5_10_0_1_len : j5_10_0_1.map List.length = [3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3] := rfl

/-- V Table 15: `J7 → 311, 52, 6`. -/
def j7_11_0_2_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 2, 7], [7, 3, 9], [1, 7, 8], [9, 5, 11], [4, 11, 8], [6, 10, 7], [6, 11, 13], [2, 8, 9], [3, 8, 10], [5, 10, 12], [4, 10, 9], [6, 12, 9]]
theorem j7_11_0_2_k6_dec : IsDecomp (edges .s7 7) j7_11_0_2_k6 := isDecomp_strip (by decide +kernel)
theorem j7_11_0_2_k6_side : WinIn 6 0 10 (j7_11_0_2_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 36, 55, 6`. -/
def j7_6_0_5_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 7], [4, 10, 5, 11, 8], [10, 6, 12], [3, 9, 10], [6, 11, 13], [4, 9, 11], [5, 12, 9]]
theorem j7_6_0_5_k6_dec : IsDecomp (edges .s7 7) j7_6_0_5_k6 := isDecomp_strip (by decide +kernel)
theorem j7_6_0_5_k6_side : WinIn 6 0 10 (j7_6_0_5_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 3, 58, 6`. -/
def j7_1_0_8_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 4, 9, 10], [3, 9, 11, 8, 7], [4, 10, 12, 5, 11], [5, 10, 6, 12, 9], [6, 11, 13]]
theorem j7_1_0_8_k6_dec : IsDecomp (edges .s7 7) j7_1_0_8_k6 := isDecomp_strip (by decide +kernel)
theorem j7_1_0_8_k6_side : WinIn 6 0 10 (j7_1_0_8_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 313, 4, 6`. -/
def j7_13_1_0_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 2, 7], [0, 5, 4], [4, 11, 8], [1, 6, 5], [3, 8, 10], [1, 7, 8], [2, 8, 9], [6, 12, 9], [9, 5, 11], [5, 10, 12], [6, 11, 13], [6, 10, 7], [7, 3, 9], [4, 10, 9]]
theorem j7_13_1_0_k6_dec : IsDecomp (edges .s7 7) j7_13_1_0_k6 := isDecomp_strip (by decide +kernel)
theorem j7_13_1_0_k6_side : WinIn 6 0 10 (j7_13_1_0_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 38, 4, 53, 6`. -/
def j7_8_1_3_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 3, 10, 8], [5, 10, 12], [2, 9, 12, 6], [6, 11, 13], [2, 8, 7], [4, 11, 8], [3, 9, 8], [6, 10, 7], [4, 10, 9], [9, 5, 11]]
theorem j7_8_1_3_k6_dec : IsDecomp (edges .s7 7) j7_8_1_3_k6 := isDecomp_strip (by decide +kernel)
theorem j7_8_1_3_k6_side : WinIn 6 0 10 (j7_8_1_3_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 33, 4, 56, 6`. -/
def j7_3_1_6_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 4, 9, 10], [3, 9, 11, 8, 7], [4, 10, 5, 11], [5, 12, 9], [6, 11, 13], [10, 6, 12]]
theorem j7_3_1_6_k6_dec : IsDecomp (edges .s7 7) j7_3_1_6_k6 := isDecomp_strip (by decide +kernel)
theorem j7_3_1_6_k6_side : WinIn 6 0 10 (j7_3_1_6_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 310, 42, 5, 6`. -/
def j7_10_2_1_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 7], [2, 7, 10, 6], [4, 10, 9], [1, 7, 8], [2, 8, 9], [7, 3, 9], [9, 5, 11], [5, 10, 12], [3, 8, 10], [6, 12, 9], [6, 11, 13], [4, 11, 8]]
theorem j7_10_2_1_k6_dec : IsDecomp (edges .s7 7) j7_10_2_1_k6 := isDecomp_strip (by decide +kernel)
theorem j7_10_2_1_k6_side : WinIn 6 0 10 (j7_10_2_1_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 35, 42, 54, 6`. -/
def j7_5_2_4_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 7], [4, 10, 5, 11], [5, 12, 9], [3, 9, 10], [4, 9, 11, 8], [10, 6, 12], [6, 11, 13]]
theorem j7_5_2_4_k6_dec : IsDecomp (edges .s7 7) j7_5_2_4_k6 := isDecomp_strip (by decide +kernel)
theorem j7_5_2_4_k6_side : WinIn 6 0 10 (j7_5_2_4_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 42, 57, 6`. -/
def j7_0_2_7_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 4, 9, 10], [3, 9, 11, 8, 7], [4, 10, 6, 13, 11], [5, 10, 12, 9], [5, 11, 6, 12]]
theorem j7_0_2_7_k6_dec : IsDecomp (edges .s7 7) j7_0_2_7_k6 := isDecomp_strip (by decide +kernel)
theorem j7_0_2_7_k6_side : WinIn 6 0 10 (j7_0_2_7_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 37, 43, 52, 6`. -/
def j7_7_3_2_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 8], [2, 9, 12, 6], [3, 8, 7], [3, 9, 8, 10], [5, 10, 12], [6, 10, 7], [4, 10, 9], [6, 11, 13], [4, 11, 8], [9, 5, 11]]
theorem j7_7_3_2_k6_dec : IsDecomp (edges .s7 7) j7_7_3_2_k6 := isDecomp_strip (by decide +kernel)
theorem j7_7_3_2_k6_side : WinIn 6 0 10 (j7_7_3_2_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 32, 43, 55, 6`. -/
def j7_2_3_5_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 4, 10], [3, 9, 11, 8, 7], [5, 10, 12], [6, 12, 9, 10], [4, 9, 5, 11], [6, 11, 13]]
theorem j7_2_3_5_k6_dec : IsDecomp (edges .s7 7) j7_2_3_5_k6 := isDecomp_strip (by decide +kernel)
theorem j7_2_3_5_k6_side : WinIn 6 0 10 (j7_2_3_5_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 39, 44, 6`. -/
def j7_9_4_0_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 7], [0, 5, 4], [1, 8, 10, 5], [2, 8, 3, 9], [2, 7, 6], [5, 11, 13, 6], [3, 10, 7], [7, 8, 9], [6, 11, 9], [4, 11, 8], [5, 12, 9], [4, 10, 9], [10, 6, 12]]
theorem j7_9_4_0_k6_dec : IsDecomp (edges .s7 7) j7_9_4_0_k6 := isDecomp_strip (by decide +kernel)
theorem j7_9_4_0_k6_side : WinIn 6 0 10 (j7_9_4_0_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 34, 44, 53, 6`. -/
def j7_4_4_3_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 7, 6], [3, 8, 10], [3, 9, 10, 7], [4, 10, 5, 11], [4, 9, 11, 8], [5, 12, 9], [6, 11, 13], [10, 6, 12]]
theorem j7_4_4_3_k6_dec : IsDecomp (edges .s7 7) j7_4_4_3_k6 := isDecomp_strip (by decide +kernel)
theorem j7_4_4_3_k6_side : WinIn 6 0 10 (j7_4_4_3_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 36, 45, 5, 6`. -/
def j7_6_5_1_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 9, 7], [1, 7, 2, 8], [2, 9, 6], [3, 10, 6, 7], [3, 9, 11, 8], [4, 10, 5, 11], [4, 9, 8], [5, 12, 6], [6, 11, 13], [8, 7, 10], [10, 9, 12]]
theorem j7_6_5_1_k6_dec : IsDecomp (edges .s7 7) j7_6_5_1_k6 := isDecomp_strip (by decide +kernel)
theorem j7_6_5_1_k6_side : WinIn 6 0 10 (j7_6_5_1_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 3, 45, 54, 6`. -/
def j7_1_5_4_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 3, 7, 6], [4, 10, 7, 8], [6, 11, 13], [4, 9, 5, 11], [8, 11, 9, 10], [3, 9, 12, 10], [5, 10, 6, 12]]
theorem j7_1_5_4_k6_dec : IsDecomp (edges .s7 7) j7_1_5_4_k6 := isDecomp_strip (by decide +kernel)
theorem j7_1_5_4_k6_side : WinIn 6 0 10 (j7_1_5_4_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 33, 46, 52, 6`. -/
def j7_3_6_2_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 8], [2, 9, 12, 6], [4, 9, 5, 11], [5, 10, 12], [6, 11, 13], [7, 8, 9, 10], [3, 9, 11, 8], [8, 4, 10], [3, 10, 6, 7]]
theorem j7_3_6_2_k6_dec : IsDecomp (edges .s7 7) j7_3_6_2_k6 := isDecomp_strip (by decide +kernel)
theorem j7_3_6_2_k6_side : WinIn 6 0 10 (j7_3_6_2_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 35, 47, 6`. -/
def j7_5_7_0_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 7], [0, 5, 4], [1, 8, 10, 5], [2, 8, 3, 9], [2, 7, 9, 6], [3, 10, 7], [4, 10, 9, 8], [4, 9, 11], [6, 11, 8, 7], [5, 11, 13, 6], [10, 6, 12], [5, 12, 9]]
theorem j7_5_7_0_k6_dec : IsDecomp (edges .s7 7) j7_5_7_0_k6 := isDecomp_strip (by decide +kernel)
theorem j7_5_7_0_k6_side : WinIn 6 0 10 (j7_5_7_0_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 47, 53, 6`. -/
def j7_0_7_3_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 8], [2, 9, 11, 13, 6], [4, 9, 5, 11], [3, 8, 4, 10], [6, 11, 8, 7], [3, 9, 10, 7], [8, 9, 12, 10], [5, 10, 6, 12]]
theorem j7_0_7_3_k6_dec : IsDecomp (edges .s7 7) j7_0_7_3_k6 := isDecomp_strip (by decide +kernel)
theorem j7_0_7_3_k6_side : WinIn 6 0 10 (j7_0_7_3_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 32, 48, 5, 6`. -/
def j7_2_8_1_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 9, 7], [1, 7, 2, 8], [2, 9, 6], [3, 10, 6, 7], [3, 9, 4, 8], [5, 11, 13, 6], [9, 12, 6, 11], [8, 11, 4, 10], [7, 8, 9, 10], [5, 10, 12]]
theorem j7_2_8_1_k6_dec : IsDecomp (edges .s7 7) j7_2_8_1_k6 := isDecomp_strip (by decide +kernel)
theorem j7_2_8_1_k6_side : WinIn 6 0 10 (j7_2_8_1_k6.headD []) := by decide +kernel

/-- V Table 15: `J7 → 3, 410, 6`. -/
def j7_1_10_0_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 7], [0, 5, 4], [1, 8, 10, 5], [2, 8, 3, 9], [2, 7, 9, 6], [3, 10, 6, 7], [4, 10, 7, 8], [4, 9, 8, 11], [5, 12, 10, 9], [5, 11, 13, 6], [9, 12, 6, 11]]
theorem j7_1_10_0_k6_dec : IsDecomp (edges .s7 7) j7_1_10_0_k6 := isDecomp_strip (by decide +kernel)
theorem j7_1_10_0_k6_side : WinIn 6 0 10 (j7_1_10_0_k6.headD []) := by decide +kernel

/-- V Table 15: `J8 → 315, 5, 6`. -/
def j8_15_0_1_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 9, 11, 7], [0, 5, 4], [7, 12, 14], [4, 11, 8], [2, 8, 9], [1, 7, 8], [3, 8, 10], [1, 6, 5], [5, 11, 10], [2, 7, 6], [10, 6, 12], [6, 11, 13], [7, 3, 9], [5, 12, 9], [4, 10, 9], [7, 13, 10]]
theorem j8_15_0_1_k6_dec : IsDecomp (edges .s7 8) j8_15_0_1_k6 := isDecomp_strip (by decide +kernel)
theorem j8_15_0_1_k6_side : WinIn 6 0 10 (j8_15_0_1_k6.headD []) := by decide +kernel

/-- V Table 15: `J8 → 310, 54, 6`. -/
def j8_10_0_4_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 3, 7, 6], [8, 4, 10], [3, 9, 10], [6, 11, 13], [10, 6, 12], [7, 13, 10], [7, 11, 8], [7, 12, 14], [5, 12, 9], [4, 9, 11], [5, 11, 10]]
theorem j8_10_0_4_k6_dec : IsDecomp (edges .s7 8) j8_10_0_4_k6 := isDecomp_strip (by decide +kernel)
theorem j8_10_0_4_k6_side : WinIn 6 0 10 (j8_10_0_4_k6.headD []) := by decide +kernel

/-- V Table 15: `J8 → 35, 57, 6`. -/
def j8_5_0_7_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 4, 11, 7], [3, 9, 12, 5, 10], [7, 13, 6, 11, 8], [9, 5, 11], [4, 10, 9], [10, 6, 12], [7, 12, 14], [11, 10, 13]]
theorem j8_5_0_7_k6_dec : IsDecomp (edges .s7 8) j8_5_0_7_k6 := isDecomp_strip (by decide +kernel)
theorem j8_5_0_7_k6_side : WinIn 6 0 10 (j8_5_0_7_k6.headD []) := by decide +kernel

/-- V Table 15: `J8 → 510, 6`. -/
def j8_0_0_10_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 4, 11, 7], [3, 9, 12, 5, 10], [6, 12, 14, 7, 13], [7, 12, 10, 11, 8], [5, 11, 13, 10, 9], [9, 4, 10, 6, 11]]
theorem j8_0_0_10_k6_dec : IsDecomp (edges .s7 8) j8_0_0_10_k6 := isDecomp_strip (by decide +kernel)
theorem j8_0_0_10_k6_side : WinIn 6 0 10 (j8_0_0_10_k6.headD []) := by decide +kernel

/-- V Table 15: `J8 → 45, 56, 6`. -/
def j8_0_5_6_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 9, 8], [2, 8, 10, 7, 6], [3, 8, 4, 9, 10], [5, 11, 7, 14, 12], [3, 9, 12, 7], [4, 10, 6, 11], [10, 13, 6, 12], [7, 13, 11, 8], [9, 5, 10, 11]]
theorem j8_0_5_6_k6_dec : IsDecomp (edges .s7 8) j8_0_5_6_k6 := isDecomp_strip (by decide +kernel)
theorem j8_0_5_6_k6_side : WinIn 6 0 10 (j8_0_5_6_k6.headD []) := by decide +kernel

/-- V Table 15: `J8 → 410, 52, 6`. -/
def j8_0_10_2_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 6, 9, 7], [1, 7, 2, 8], [2, 9, 11, 6], [3, 9, 4, 10], [3, 8, 10, 7], [4, 11, 7, 8], [5, 11, 8, 9], [5, 10, 9, 12], [6, 13, 11, 10], [6, 12, 14, 7], [10, 13, 7, 12]]
theorem j8_0_10_2_k6_dec : IsDecomp (edges .s7 8) j8_0_10_2_k6 := isDecomp_strip (by decide +kernel)
theorem j8_0_10_2_k6_side : WinIn 6 0 10 (j8_0_10_2_k6.headD []) := by decide +kernel

/-- V Table 15: `J9 → 319, 6`. -/
def j9_19_0_0_k6 : List (List ℕ) := [[3, 7, 4, 8, 5, 6], [0, 5, 4], [0, 6, 7], [1, 6, 8], [5, 1, 7], [2, 8, 7], [2, 9, 6], [7, 12, 9], [5, 11, 12], [10, 6, 12], [8, 13, 15], [3, 8, 10], [12, 8, 14], [3, 9, 4], [9, 8, 11], [4, 10, 11], [5, 10, 9], [7, 13, 10], [6, 11, 13], [7, 14, 11]]
theorem j9_19_0_0_k6_dec : IsDecomp (edges .s7 9) j9_19_0_0_k6 := isDecomp_strip (by decide +kernel)
theorem j9_19_0_0_k6_side : WinIn 6 0 10 (j9_19_0_0_k6.headD []) := by decide +kernel

/-- V Table 15: `J9 → 413, 5, 6`. -/
def j9_0_13_1_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 9, 7], [1, 7, 2, 8], [2, 9, 11, 6], [3, 9, 6, 7], [3, 8, 4, 10], [4, 9, 8, 11], [5, 12, 10, 6], [5, 11, 13, 10], [6, 12, 8, 13], [7, 13, 15, 8], [7, 12, 9, 10], [8, 14, 11, 10], [7, 14, 12, 11]]
theorem j9_0_13_1_k6_dec : IsDecomp (edges .s7 9) j9_0_13_1_k6 := isDecomp_strip (by decide +kernel)
theorem j9_0_13_1_k6_side : WinIn 6 0 10 (j9_0_13_1_k6.headD []) := by decide +kernel

/-- V Table 15: `J10 → 416, 6`. -/
def j10_0_16_0_k6 : List (List ℕ) := [[5, 8, 6, 3, 4, 7], [0, 6, 1, 7], [0, 5, 9, 4], [1, 8, 10, 5], [2, 8, 3, 9], [2, 7, 9, 6], [3, 10, 12, 7], [4, 11, 6, 5], [4, 10, 7, 8], [9, 12, 5, 11], [6, 13, 9, 10], [6, 12, 11, 7], [11, 14, 7, 13], [12, 15, 9, 14], [8, 15, 13, 12], [8, 14, 16, 9], [8, 13, 10, 11]]
theorem j10_0_16_0_k6_dec : IsDecomp (edges .s7 10) j10_0_16_0_k6 := isDecomp_strip (by decide +kernel)
theorem j10_0_16_0_k6_side : WinIn 6 0 10 (j10_0_16_0_k6.headD []) := by decide +kernel

/-- V Table 15: `J12 → 326, 6`. -/
def j12_26_0_0_k6 : List (List ℕ) := [[3, 7, 4, 8, 5, 6], [0, 5, 4], [5, 1, 7], [1, 6, 8], [0, 6, 7], [2, 8, 7], [2, 9, 6], [3, 9, 8], [4, 9, 11], [5, 10, 9], [9, 14, 16], [13, 9, 15], [3, 10, 4], [10, 16, 13], [10, 15, 17], [5, 11, 12], [8, 15, 11], [11, 17, 14], [8, 14, 10], [7, 11, 10], [11, 16, 18], [10, 6, 12], [7, 12, 9], [12, 15, 14], [8, 13, 12], [6, 11, 13], [7, 13, 14]]
theorem j12_26_0_0_k6_dec : IsDecomp (edges .s7 12) j12_26_0_0_k6 := isDecomp_strip (by decide +kernel)
theorem j12_26_0_0_k6_side : WinIn 6 0 10 (j12_26_0_0_k6.headD []) := by decide +kernel

/-- V Table 15: `J8 → 313, 52, 7`. -/
def j8_13_0_2_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 7], [1, 7, 10, 13, 6], [6, 2, 8], [7, 12, 14], [2, 7, 9], [4, 9, 11], [3, 8, 7], [5, 12, 9], [3, 9, 10], [4, 10, 5], [5, 11, 6], [10, 6, 12], [8, 11, 10], [11, 7, 13]]
theorem j8_13_0_2_k7_dec : IsDecomp (edges .s7 8) j8_13_0_2_k7 := isDecomp_strip (by decide +kernel)
theorem j8_13_0_2_k7_side : WinIn 7 0 10 (j8_13_0_2_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 38, 55, 7`. -/
def j8_8_0_5_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 2, 9, 7], [6, 1, 7, 2, 8], [3, 10, 12, 6, 7], [8, 3, 9, 11, 10], [4, 11, 5], [4, 10, 9], [5, 12, 9], [5, 10, 6], [6, 11, 13], [7, 13, 10], [7, 11, 8], [7, 12, 14]]
theorem j8_8_0_5_k7_dec : IsDecomp (edges .s7 8) j8_8_0_5_k7 := isDecomp_strip (by decide +kernel)
theorem j8_8_0_5_k7_side : WinIn 7 0 10 (j8_8_0_5_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 33, 58, 7`. -/
def j8_3_0_8_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 2, 9, 7], [6, 1, 7, 2, 8], [3, 10, 12, 6, 7], [8, 3, 9, 11, 10], [4, 9, 12, 5, 11], [4, 10, 13, 6, 5], [5, 10, 9], [7, 8, 11, 6, 10], [7, 12, 14], [11, 7, 13]]
theorem j8_3_0_8_k7_dec : IsDecomp (edges .s7 8) j8_3_0_8_k7 := isDecomp_strip (by decide +kernel)
theorem j8_3_0_8_k7_side : WinIn 7 0 10 (j8_3_0_8_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 315, 4, 7`. -/
def j8_15_1_0_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 4], [1, 7, 3, 8], [1, 6, 5], [6, 2, 8], [0, 6, 7], [7, 11, 8], [8, 4, 10], [6, 11, 13], [7, 13, 10], [7, 12, 14], [2, 7, 9], [4, 9, 11], [5, 11, 10], [3, 9, 10], [10, 6, 12], [5, 12, 9]]
theorem j8_15_1_0_k7_dec : IsDecomp (edges .s7 8) j8_15_1_0_k7 := isDecomp_strip (by decide +kernel)
theorem j8_15_1_0_k7_side : WinIn 7 0 10 (j8_15_1_0_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 310, 4, 53, 7`. -/
def j8_10_1_3_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [2, 9, 7, 10, 6], [3, 8, 10], [4, 10, 5], [3, 9, 5, 11, 7], [6, 13, 7], [5, 12, 6], [2, 8, 7], [7, 12, 14], [6, 11, 8], [10, 9, 12], [4, 9, 11], [11, 10, 13]]
theorem j8_10_1_3_k7_dec : IsDecomp (edges .s7 8) j8_10_1_3_k7 := isDecomp_strip (by decide +kernel)
theorem j8_10_1_3_k7_side : WinIn 7 0 10 (j8_10_1_3_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 35, 4, 56, 7`. -/
def j8_5_1_6_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 4, 11, 8], [4, 10, 7, 6, 5], [5, 10, 12], [6, 12, 9, 10, 11], [9, 5, 11], [6, 13, 10], [11, 7, 13], [7, 12, 14]]
theorem j8_5_1_6_k7_dec : IsDecomp (edges .s7 8) j8_5_1_6_k7 := isDecomp_strip (by decide +kernel)
theorem j8_5_1_6_k7_side : WinIn 7 0 10 (j8_5_1_6_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 4, 59, 7`. -/
def j8_0_1_9_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 4, 11, 8], [4, 10, 7, 6, 5], [9, 5, 12, 10, 11], [5, 11, 13, 6, 10], [6, 12, 14, 7, 11], [9, 10, 13, 7, 12]]
theorem j8_0_1_9_k7_dec : IsDecomp (edges .s7 8) j8_0_1_9_k7 := isDecomp_strip (by decide +kernel)
theorem j8_0_1_9_k7_side : WinIn 7 0 10 (j8_0_1_9_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 312, 42, 5, 7`. -/
def j8_12_2_1_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [2, 7, 9], [6, 2, 8], [3, 8, 11, 7], [3, 9, 10], [5, 11, 6], [4, 10, 5], [8, 7, 10], [7, 12, 14], [5, 12, 9], [10, 6, 12], [4, 9, 11], [11, 10, 13], [6, 13, 7]]
theorem j8_12_2_1_k7_dec : IsDecomp (edges .s7 8) j8_12_2_1_k7 := isDecomp_strip (by decide +kernel)
theorem j8_12_2_1_k7_side : WinIn 7 0 10 (j8_12_2_1_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 37, 42, 54, 7`. -/
def j8_7_2_4_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 4, 11, 8], [4, 10, 5], [7, 14, 12, 10], [5, 12, 9], [6, 12, 7], [9, 10, 11], [11, 7, 13], [5, 11, 6], [6, 13, 10]]
theorem j8_7_2_4_k7_dec : IsDecomp (edges .s7 8) j8_7_2_4_k7 := isDecomp_strip (by decide +kernel)
theorem j8_7_2_4_k7_side : WinIn 7 0 10 (j8_7_2_4_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 32, 42, 57, 7`. -/
def j8_2_2_7_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 4, 11, 8], [4, 10, 7, 6, 5], [9, 5, 12, 10, 11], [5, 11, 6, 10], [11, 7, 13], [6, 12, 9, 10, 13], [7, 12, 14]]
theorem j8_2_2_7_k7_dec : IsDecomp (edges .s7 8) j8_2_2_7_k7 := isDecomp_strip (by decide +kernel)
theorem j8_2_2_7_k7_side : WinIn 7 0 10 (j8_2_2_7_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 39, 43, 52, 7`. -/
def j8_9_3_2_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 3, 7], [3, 9, 10], [4, 10, 5], [6, 12, 14, 7], [4, 9, 11], [5, 12, 9], [7, 12, 10], [5, 11, 6], [11, 7, 13], [6, 13, 10], [8, 11, 10]]
theorem j8_9_3_2_k7_dec : IsDecomp (edges .s7 8) j8_9_3_2_k7 := isDecomp_strip (by decide +kernel)
theorem j8_9_3_2_k7_side : WinIn 7 0 10 (j8_9_3_2_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 34, 43, 55, 7`. -/
def j8_4_3_5_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 4, 11, 8], [4, 10, 7, 6, 5], [5, 12, 10, 9], [5, 11, 10], [6, 13, 10], [11, 7, 13], [7, 12, 14], [9, 12, 6, 11]]
theorem j8_4_3_5_k7_dec : IsDecomp (edges .s7 8) j8_4_3_5_k7 := isDecomp_strip (by decide +kernel)
theorem j8_4_3_5_k7_side : WinIn 7 0 10 (j8_4_3_5_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 311, 44, 7`. -/
def j8_11_4_0_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 7], [0, 6, 5, 4], [1, 6, 8], [2, 9, 7, 6], [2, 8, 3, 7], [3, 9, 10], [4, 9, 11], [5, 11, 10], [5, 12, 9], [6, 11, 13], [7, 13, 10], [7, 12, 14], [8, 4, 10], [7, 11, 8], [10, 6, 12]]
theorem j8_11_4_0_k7_dec : IsDecomp (edges .s7 8) j8_11_4_0_k7 := isDecomp_strip (by decide +kernel)
theorem j8_11_4_0_k7_side : WinIn 7 0 10 (j8_11_4_0_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 36, 44, 53, 7`. -/
def j8_6_4_3_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 11, 8], [4, 9, 5, 11], [4, 10, 5], [6, 11, 10, 7], [5, 12, 6], [7, 12, 14], [11, 7, 13], [10, 9, 12], [6, 13, 10]]
theorem j8_6_4_3_k7_dec : IsDecomp (edges .s7 8) j8_6_4_3_k7 := isDecomp_strip (by decide +kernel)
theorem j8_6_4_3_k7_side : WinIn 7 0 10 (j8_6_4_3_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 3, 44, 56, 7`. -/
def j8_1_4_6_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 4, 11, 8], [4, 10, 7, 6, 5], [9, 5, 12, 10, 11], [5, 11, 13, 10], [6, 11, 7, 13], [7, 12, 14], [6, 12, 9, 10]]
theorem j8_1_4_6_k7_dec : IsDecomp (edges .s7 8) j8_1_4_6_k7 := isDecomp_strip (by decide +kernel)
theorem j8_1_4_6_k7_side : WinIn 7 0 10 (j8_1_4_6_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 38, 45, 5, 7`. -/
def j8_8_5_1_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [2, 9, 7, 6], [2, 8, 3, 7], [3, 9, 4, 10], [4, 11, 9, 5], [5, 11, 10], [6, 11, 13], [5, 12, 6], [6, 10, 8], [7, 11, 8], [7, 13, 10], [7, 12, 14], [10, 9, 12]]
theorem j8_8_5_1_k7_dec : IsDecomp (edges .s7 8) j8_8_5_1_k7 := isDecomp_strip (by decide +kernel)
theorem j8_8_5_1_k7_side : WinIn 7 0 10 (j8_8_5_1_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 33, 45, 54, 7`. -/
def j8_3_5_4_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 4, 11, 8], [4, 10, 6, 5], [5, 12, 10, 9], [9, 12, 6, 11], [5, 11, 13, 10], [6, 13, 7], [7, 11, 10], [7, 12, 14]]
theorem j8_3_5_4_k7_dec : IsDecomp (edges .s7 8) j8_3_5_4_k7 := isDecomp_strip (by decide +kernel)
theorem j8_3_5_4_k7_side : WinIn 7 0 10 (j8_3_5_4_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 35, 46, 52, 7`. -/
def j8_5_6_2_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 3, 7], [3, 9, 4, 10], [4, 11, 6, 5], [5, 10, 12], [6, 13, 10], [6, 12, 14, 7], [7, 12, 9, 10], [9, 5, 11], [8, 11, 10], [11, 7, 13]]
theorem j8_5_6_2_k7_dec : IsDecomp (edges .s7 8) j8_5_6_2_k7 := isDecomp_strip (by decide +kernel)
theorem j8_5_6_2_k7_side : WinIn 7 0 10 (j8_5_6_2_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 46, 55, 7`. -/
def j8_0_6_5_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 4, 11, 8], [4, 10, 13, 6, 5], [9, 10, 6, 11], [5, 10, 12, 9], [6, 12, 14, 7], [5, 11, 7, 12], [7, 13, 11, 10]]
theorem j8_0_6_5_k7_dec : IsDecomp (edges .s7 8) j8_0_6_5_k7 := isDecomp_strip (by decide +kernel)
theorem j8_0_6_5_k7_side : WinIn 7 0 10 (j8_0_6_5_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 37, 47, 7`. -/
def j8_7_7_0_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 7], [0, 6, 5, 4], [1, 6, 8], [2, 9, 7, 6], [2, 8, 3, 7], [3, 9, 4, 10], [4, 11, 8], [5, 12, 10, 9], [9, 12, 6, 11], [5, 11, 10], [6, 13, 10], [7, 12, 14], [8, 7, 10], [11, 7, 13]]
theorem j8_7_7_0_k7_dec : IsDecomp (edges .s7 8) j8_7_7_0_k7 := isDecomp_strip (by decide +kernel)
theorem j8_7_7_0_k7_side : WinIn 7 0 10 (j8_7_7_0_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 32, 47, 53, 7`. -/
def j8_2_7_3_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 11, 8], [4, 9, 5, 11], [4, 10, 6, 5], [5, 10, 12], [6, 12, 14, 7], [6, 11, 13], [7, 12, 9, 10], [7, 13, 10, 11]]
theorem j8_2_7_3_k7_dec : IsDecomp (edges .s7 8) j8_2_7_3_k7 := isDecomp_strip (by decide +kernel)
theorem j8_2_7_3_k7_side : WinIn 7 0 10 (j8_2_7_3_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 34, 48, 5, 7`. -/
def j8_4_8_1_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [2, 9, 7, 6], [2, 8, 3, 7], [3, 9, 4, 10], [4, 11, 6, 5], [5, 10, 12], [9, 5, 11], [6, 13, 7, 8], [6, 12, 9, 10], [7, 12, 14], [7, 11, 13, 10], [8, 11, 10]]
theorem j8_4_8_1_k7_dec : IsDecomp (edges .s7 8) j8_4_8_1_k7 := isDecomp_strip (by decide +kernel)
theorem j8_4_8_1_k7_side : WinIn 7 0 10 (j8_4_8_1_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 3, 49, 52, 7`. -/
def j8_1_9_2_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 3, 7], [3, 9, 4, 10], [4, 11, 6, 5], [5, 12, 10, 9], [6, 12, 14, 7], [6, 13, 11, 10], [7, 13, 10], [8, 11, 5, 10], [9, 12, 7, 11]]
theorem j8_1_9_2_k7_dec : IsDecomp (edges .s7 8) j8_1_9_2_k7 := isDecomp_strip (by decide +kernel)
theorem j8_1_9_2_k7_side : WinIn 7 0 10 (j8_1_9_2_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 33, 410, 7`. -/
def j8_3_10_0_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 7], [0, 6, 5, 4], [1, 6, 8], [2, 9, 7, 6], [2, 8, 3, 7], [3, 9, 4, 10], [4, 11, 8], [5, 12, 10, 9], [9, 12, 6, 11], [5, 11, 13, 10], [7, 13, 6, 10], [8, 7, 11, 10], [7, 12, 14]]
theorem j8_3_10_0_k7_dec : IsDecomp (edges .s7 8) j8_3_10_0_k7 := isDecomp_strip (by decide +kernel)
theorem j8_3_10_0_k7_side : WinIn 7 0 10 (j8_3_10_0_k7.headD []) := by decide +kernel

/-- V Table 15: `J8 → 411, 5, 7`. -/
def j8_0_11_1_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [2, 9, 7, 6], [2, 8, 3, 7], [3, 9, 4, 10], [4, 11, 6, 5], [5, 10, 6, 12], [7, 14, 12, 10], [6, 13, 10, 8], [9, 12, 7, 11], [5, 11, 10, 9], [7, 13, 11, 8]]
theorem j8_0_11_1_k7_dec : IsDecomp (edges .s7 8) j8_0_11_1_k7 := isDecomp_strip (by decide +kernel)
theorem j8_0_11_1_k7_side : WinIn 7 0 10 (j8_0_11_1_k7.headD []) := by decide +kernel

/-- V Table 15: `J9 → 317, 5, 7`. -/
def j9_17_0_1_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 4], [6, 2, 8], [0, 6, 7], [2, 7, 13, 11, 9], [6, 13, 10], [1, 7, 8], [1, 6, 5], [8, 13, 15], [4, 10, 9], [5, 12, 9], [5, 11, 10], [6, 12, 11], [7, 3, 9], [3, 8, 10], [4, 11, 8], [12, 8, 14], [7, 12, 10], [7, 14, 11]]
theorem j9_17_0_1_k7_dec : IsDecomp (edges .s7 9) j9_17_0_1_k7 := isDecomp_strip (by decide +kernel)
theorem j9_17_0_1_k7_side : WinIn 7 0 10 (j9_17_0_1_k7.headD []) := by decide +kernel

/-- V Table 15: `J9 → 312, 54, 7`. -/
def j9_12_0_4_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 2, 9, 7], [6, 1, 7, 2, 8], [3, 8, 12, 6, 7], [8, 13, 15], [3, 9, 10], [4, 9, 11], [4, 10, 5], [5, 12, 9], [5, 11, 6], [11, 7, 13], [6, 13, 10], [8, 14, 11], [8, 7, 10], [7, 12, 14], [10, 11, 12]]
theorem j9_12_0_4_k7_dec : IsDecomp (edges .s7 9) j9_12_0_4_k7 := isDecomp_strip (by decide +kernel)
theorem j9_12_0_4_k7_side : WinIn 7 0 10 (j9_12_0_4_k7.headD []) := by decide +kernel

/-- V Table 15: `J9 → 37, 57, 7`. -/
def j9_7_0_7_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 2, 9, 7], [6, 1, 7, 2, 8], [3, 10, 12, 6, 7], [8, 3, 9, 11, 10], [4, 11, 5], [7, 14, 11, 13, 10], [5, 10, 6], [4, 10, 9], [7, 11, 8], [6, 11, 12, 7, 13], [12, 8, 14], [8, 13, 15], [5, 12, 9]]
theorem j9_7_0_7_k7_dec : IsDecomp (edges .s7 9) j9_7_0_7_k7 := isDecomp_strip (by decide +kernel)
theorem j9_7_0_7_k7_side : WinIn 7 0 10 (j9_7_0_7_k7.headD []) := by decide +kernel

/-- V Table 15: `J9 → 32, 510, 7`. -/
def j9_2_0_10_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 2, 9, 7], [6, 1, 7, 2, 8], [3, 10, 12, 6, 7], [8, 3, 9, 11, 10], [4, 9, 12, 5, 11], [4, 10, 13, 6, 5], [5, 10, 9], [7, 8, 11, 6, 10], [11, 12, 14, 7, 13], [7, 12, 8, 14, 11], [8, 13, 15]]
theorem j9_2_0_10_k7_dec : IsDecomp (edges .s7 9) j9_2_0_10_k7 := isDecomp_strip (by decide +kernel)
theorem j9_2_0_10_k7_side : WinIn 7 0 10 (j9_2_0_10_k7.headD []) := by decide +kernel

/-- V Table 15: `J9 → 44, 58, 7`. -/
def j9_0_4_8_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 11, 12, 8], [4, 9, 12, 5, 11], [4, 10, 9, 5], [5, 10, 7, 12, 6], [10, 11, 7, 14, 12], [6, 10, 13, 7], [11, 14, 8, 15, 13], [8, 13, 6, 11]]
theorem j9_0_4_8_k7_dec : IsDecomp (edges .s7 9) j9_0_4_8_k7 := isDecomp_strip (by decide +kernel)
theorem j9_0_4_8_k7_side : WinIn 7 0 10 (j9_0_4_8_k7.headD []) := by decide +kernel

/-- V Table 15: `J9 → 49, 54, 7`. -/
def j9_0_9_4_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 1, 7], [6, 2, 9, 7, 8], [2, 8, 10, 3, 7], [3, 9, 11, 12, 8], [4, 9, 5, 11], [4, 10, 6, 5], [5, 10, 9, 12], [6, 13, 10, 7], [7, 13, 8, 14], [8, 15, 13, 11], [10, 11, 6, 12], [7, 12, 14, 11]]
theorem j9_0_9_4_k7_dec : IsDecomp (edges .s7 9) j9_0_9_4_k7 := isDecomp_strip (by decide +kernel)
theorem j9_0_9_4_k7_side : WinIn 7 0 10 (j9_0_9_4_k7.headD []) := by decide +kernel

/-- V Table 15: `J9 → 414, 7`. -/
def j9_0_14_0_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 7], [0, 6, 5, 4], [1, 6, 2, 8], [2, 7, 3, 9], [3, 8, 4, 10], [4, 9, 5, 11], [5, 10, 6, 12], [6, 7, 10, 8], [6, 11, 7, 13], [7, 14, 11, 9], [8, 15, 13, 11], [10, 13, 8, 12], [9, 10, 11, 12], [7, 12, 14, 8]]
theorem j9_0_14_0_k7_dec : IsDecomp (edges .s7 9) j9_0_14_0_k7 := isDecomp_strip (by decide +kernel)
theorem j9_0_14_0_k7_side : WinIn 7 0 10 (j9_0_14_0_k7.headD []) := by decide +kernel

/-- V Table 15: `J10 → 321, 7`. -/
def j10_21_0_0_k7 : List (List ℕ) := [[3, 4, 8, 5, 9, 7, 6], [0, 7, 4], [0, 6, 5], [2, 9, 6], [2, 8, 7], [5, 1, 7], [1, 6, 8], [3, 9, 8], [3, 10, 7], [9, 14, 16], [12, 8, 14], [7, 14, 11], [4, 9, 11], [5, 11, 12], [6, 11, 13], [7, 13, 12], [10, 6, 12], [8, 13, 15], [8, 11, 10], [9, 13, 10], [4, 10, 5], [9, 15, 12]]
theorem j10_21_0_0_k7_dec : IsDecomp (edges .s7 10) j10_21_0_0_k7 := isDecomp_strip (by decide +kernel)
theorem j10_21_0_0_k7_side : WinIn 7 0 10 (j10_21_0_0_k7.headD []) := by decide +kernel

/-- V Table 15: `J10 → 3, 512, 7`. -/
def j10_1_0_12_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 2, 9, 7], [6, 1, 7, 2, 8], [3, 10, 12, 6, 7], [8, 3, 9, 11, 10], [4, 9, 12, 5, 11], [4, 10, 13, 6, 5], [5, 10, 9], [7, 8, 11, 6, 10], [11, 7, 14, 12, 13], [7, 13, 15, 8, 12], [8, 14, 16, 9, 13], [11, 12, 15, 9, 14]]
theorem j10_1_0_12_k7_dec : IsDecomp (edges .s7 10) j10_1_0_12_k7 := isDecomp_strip (by decide +kernel)
theorem j10_1_0_12_k7_side : WinIn 7 0 10 (j10_1_0_12_k7.headD []) := by decide +kernel

/-- V Table 15: `J11 → 514, 7`. -/
def j11_0_0_14_k7 : List (List ℕ) := [[5, 8, 9, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 2, 9, 7], [6, 1, 7, 2, 8], [3, 10, 12, 6, 7], [8, 3, 9, 11, 10], [4, 9, 12, 5, 11], [4, 10, 13, 6, 5], [7, 13, 9, 5, 10], [6, 11, 14, 9, 10], [7, 14, 12, 11, 8], [11, 7, 12, 8, 13], [8, 14, 16, 13, 15], [9, 15, 17, 10, 16], [12, 13, 14, 10, 15]]
theorem j11_0_0_14_k7_dec : IsDecomp (edges .s7 11) j11_0_0_14_k7 := isDecomp_strip (by decide +kernel)
theorem j11_0_0_14_k7_side : WinIn 7 0 10 (j11_0_0_14_k7.headD []) := by decide +kernel

/-- V Table 15: `J13 → 328, 7`. -/
def j13_28_0_0_k7 : List (List ℕ) := [[3, 4, 8, 5, 9, 7, 6], [0, 6, 5], [0, 7, 4], [5, 1, 7], [1, 6, 8], [2, 8, 7], [2, 9, 6], [3, 9, 8], [3, 10, 7], [4, 10, 9], [9, 14, 13], [4, 11, 5], [5, 10, 12], [6, 12, 11], [6, 13, 10], [7, 13, 12], [12, 8, 14], [8, 13, 11], [8, 15, 10], [12, 17, 19], [10, 17, 11], [16, 12, 18], [9, 16, 11], [13, 16, 15], [14, 10, 16], [7, 14, 11], [9, 15, 12], [11, 18, 15], [15, 14, 17]]
theorem j13_28_0_0_k7_dec : IsDecomp (edges .s7 13) j13_28_0_0_k7 := isDecomp_strip (by decide +kernel)
theorem j13_28_0_0_k7_side : WinIn 7 0 10 (j13_28_0_0_k7.headD []) := by decide +kernel

end Alspach.JFW.Sof7
