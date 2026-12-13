module

public import Alspach.Sof7

@[expose] public section

/-!
# Strip S7: Table 14 (Lemma 72), k = 14..17 (generated from V's tables)

Every entry is kernel-checked (`checkCover`, SofCheck); the `k`-cycle is listed first.
Side conditions: `WinIn k 0 10` (Lemma 71, Table 13), `StarM` (Lemma 72, Table 14).
-/

namespace Alspach.JFW.Sof7

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofGlue

/-- V Table 15: `J7 → 57, 14∗`. -/
def j7_0_0_7_k14s : List (List ℕ) := [[0, 6, 13, 11, 9, 2, 8, 10, 12, 5, 1, 7, 3, 4], [0, 5, 8, 4, 7], [1, 6, 9, 3, 8], [3, 10, 4, 5, 6], [5, 11, 4, 9, 7], [2, 7, 8, 11, 6], [6, 10, 5, 9, 8], [6, 12, 9, 10, 7]]
theorem j7_0_0_7_k14s_dec : IsDecomp (edges .s7 7) j7_0_0_7_k14s := isDecomp_strip (by decide +kernel)
theorem j7_0_0_7_k14s_side : StarM .s7 7 14 (j7_0_0_7_k14s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 35, 45, 14∗`. -/
def j7_5_5_0_k14s : List (List ℕ) := [[0, 6, 13, 11, 9, 2, 8, 10, 12, 5, 1, 7, 3, 4], [0, 5, 7], [1, 6, 8], [3, 10, 5, 6], [2, 7, 9, 6], [3, 9, 4, 8], [4, 11, 5], [4, 10, 7], [6, 12, 9, 10], [5, 9, 8], [6, 11, 8, 7]]
theorem j7_5_5_0_k14s_dec : IsDecomp (edges .s7 7) j7_5_5_0_k14s := isDecomp_strip (by decide +kernel)
theorem j7_5_5_0_k14s_side : StarM .s7 7 14 (j7_5_5_0_k14s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 3, 48, 14∗`. -/
def j7_1_8_0_k14s : List (List ℕ) := [[0, 6, 13, 11, 9, 2, 8, 10, 12, 5, 1, 7, 3, 4], [0, 5, 7], [1, 6, 5, 8], [3, 8, 4, 10], [3, 9, 8, 6], [2, 7, 9, 6], [4, 9, 5, 11], [4, 5, 10, 7], [6, 11, 8, 7], [6, 12, 9, 10]]
theorem j7_1_8_0_k14s_dec : IsDecomp (edges .s7 7) j7_1_8_0_k14s := isDecomp_strip (by decide +kernel)
theorem j7_1_8_0_k14s_side : StarM .s7 7 14 (j7_1_8_0_k14s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 314, 14∗`. -/
def j8_14_0_0_k14s : List (List ℕ) := [[1, 7, 14, 12, 10, 13, 6, 2, 8, 3, 9, 11, 4, 5], [0, 7, 4], [0, 6, 5], [3, 7, 6], [3, 10, 4], [6, 12, 9], [1, 6, 8], [5, 12, 7], [2, 7, 9], [11, 7, 13], [5, 11, 8], [4, 9, 8], [8, 7, 10], [5, 10, 9], [6, 11, 10]]
theorem j8_14_0_0_k14s_dec : IsDecomp (edges .s7 8) j8_14_0_0_k14s := isDecomp_strip (by decide +kernel)
theorem j8_14_0_0_k14s_side : StarM .s7 8 14 (j8_14_0_0_k14s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 414, 14∗`. -/
def j10_0_14_0_k14s : List (List ℕ) := [[5, 4, 3, 6, 8, 10, 12, 15, 13, 11, 14, 16, 9, 7], [0, 6, 1, 7], [0, 5, 8, 4], [1, 8, 11, 5], [2, 7, 3, 9], [2, 8, 7, 6], [3, 8, 9, 10], [4, 10, 7, 11], [4, 9, 14, 7], [9, 5, 12, 11], [5, 10, 11, 6], [6, 10, 13, 9], [6, 12, 7, 13], [9, 15, 8, 12], [12, 13, 8, 14]]
theorem j10_0_14_0_k14s_dec : IsDecomp (edges .s7 10) j10_0_14_0_k14s := isDecomp_strip (by decide +kernel)
theorem j10_0_14_0_k14s_side : StarM .s7 10 14 (j10_0_14_0_k14s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 312, 5, 15∗`. -/
def j8_12_0_1_k15s : List (List ℕ) := [[0, 7, 14, 12, 10, 13, 11, 9, 2, 8, 5, 1, 6, 3, 4], [5, 0, 6, 2, 7], [8, 4, 10], [6, 13, 7], [4, 11, 7], [4, 9, 5], [1, 7, 8], [3, 10, 7], [6, 10, 9], [3, 9, 8], [5, 11, 10], [5, 12, 6], [7, 12, 9], [6, 11, 8]]
theorem j8_12_0_1_k15s_dec : IsDecomp (edges .s7 8) j8_12_0_1_k15s := isDecomp_strip (by decide +kernel)
theorem j8_12_0_1_k15s_side : StarM .s7 8 15 (j8_12_0_1_k15s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 34, 4, 55, 15∗`. -/
def j8_4_1_5_k15s : List (List ℕ) := [[0, 7, 14, 12, 10, 13, 11, 9, 2, 8, 5, 1, 6, 3, 4], [5, 0, 6, 8, 7], [1, 7, 4, 10, 8], [2, 7, 9, 5, 6], [3, 8, 4, 11, 7], [3, 9, 10], [4, 9, 8, 11, 5], [6, 13, 7], [7, 12, 5, 10], [6, 11, 10], [6, 12, 9]]
theorem j8_4_1_5_k15s_dec : IsDecomp (edges .s7 8) j8_4_1_5_k15s := isDecomp_strip (by decide +kernel)
theorem j8_4_1_5_k15s_side : StarM .s7 8 15 (j8_4_1_5_k15s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 311, 42, 15∗`. -/
def j8_11_2_0_k15s : List (List ℕ) := [[0, 7, 14, 12, 10, 13, 11, 9, 2, 8, 5, 1, 6, 3, 4], [0, 6, 5], [1, 7, 6, 8], [2, 7, 13, 6], [6, 12, 9], [5, 10, 9], [3, 8, 10], [4, 11, 5], [6, 11, 10], [4, 10, 7], [5, 12, 7], [7, 3, 9], [4, 9, 8], [7, 11, 8]]
theorem j8_11_2_0_k15s_dec : IsDecomp (edges .s7 8) j8_11_2_0_k15s := isDecomp_strip (by decide +kernel)
theorem j8_11_2_0_k15s_side : StarM .s7 8 15 (j8_11_2_0_k15s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 49, 5, 15∗`. -/
def j8_0_9_1_k15s : List (List ℕ) := [[0, 7, 14, 12, 10, 13, 11, 9, 2, 8, 5, 1, 6, 3, 4], [5, 0, 6, 8, 7], [1, 7, 4, 8], [2, 7, 9, 6], [3, 9, 4, 10], [3, 8, 10, 7], [4, 11, 6, 5], [5, 10, 9, 12], [6, 12, 7, 13], [6, 10, 11, 7], [5, 11, 8, 9]]
theorem j8_0_9_1_k15s_dec : IsDecomp (edges .s7 8) j8_0_9_1_k15s := isDecomp_strip (by decide +kernel)
theorem j8_0_9_1_k15s_side : StarM .s7 8 15 (j8_0_9_1_k15s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 316, 15∗`. -/
def j9_16_0_0_k15s : List (List ℕ) := [[5, 1, 8, 15, 13, 6, 3, 4, 10, 12, 14, 11, 9, 2, 7], [0, 7, 4], [0, 6, 5], [1, 7, 6], [7, 14, 8], [11, 7, 13], [6, 2, 8], [3, 9, 8], [3, 10, 7], [8, 13, 10], [5, 12, 8], [4, 11, 8], [5, 11, 10], [6, 12, 11], [4, 9, 5], [6, 10, 9], [7, 12, 9]]
theorem j9_16_0_0_k15s_dec : IsDecomp (edges .s7 9) j9_16_0_0_k15s := isDecomp_strip (by decide +kernel)
theorem j9_16_0_0_k15s_side : StarM .s7 9 15 (j9_16_0_0_k15s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 412, 15∗`. -/
def j9_0_12_0_k15s : List (List ℕ) := [[5, 1, 8, 15, 13, 10, 12, 14, 11, 9, 2, 6, 3, 4, 7], [0, 6, 1, 7], [0, 5, 8, 4], [3, 10, 8, 7], [4, 9, 5, 11], [4, 10, 6, 5], [5, 10, 9, 12], [6, 9, 3, 8], [6, 12, 7, 13], [7, 2, 8, 9], [8, 14, 7, 11], [6, 11, 10, 7], [11, 12, 8, 13]]
theorem j9_0_12_0_k15s_dec : IsDecomp (edges .s7 9) j9_0_12_0_k15s := isDecomp_strip (by decide +kernel)
theorem j9_0_12_0_k15s_side : StarM .s7 9 15 (j9_0_12_0_k15s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 511, 15∗`. -/
def j10_0_0_11_k15s : List (List ℕ) := [[5, 8, 10, 12, 15, 13, 11, 14, 16, 9, 2, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 8, 9, 7], [1, 7, 3, 9, 6], [2, 8, 3, 10, 7], [4, 10, 5, 9, 11], [4, 9, 12, 6, 5], [5, 11, 8, 14, 12], [6, 13, 7, 11, 10], [6, 11, 12, 8, 7], [7, 12, 13, 9, 14], [9, 15, 8, 13, 10]]
theorem j10_0_0_11_k15s_dec : IsDecomp (edges .s7 10) j10_0_0_11_k15s := isDecomp_strip (by decide +kernel)
theorem j10_0_0_11_k15s_side : StarM .s7 10 15 (j10_0_0_11_k15s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 314, 5, 16∗`. -/
def j9_14_0_1_k16s : List (List ℕ) := [[0, 7, 5, 1, 8, 15, 13, 10, 12, 14, 11, 9, 2, 6, 3, 4], [0, 6, 5], [6, 1, 7, 14, 8], [3, 9, 8], [8, 4, 10], [2, 8, 7], [3, 10, 7], [6, 13, 7], [4, 11, 7], [8, 13, 11], [4, 9, 5], [7, 12, 9], [5, 12, 8], [6, 12, 11], [6, 10, 9], [5, 11, 10]]
theorem j9_14_0_1_k16s_dec : IsDecomp (edges .s7 9) j9_14_0_1_k16s := isDecomp_strip (by decide +kernel)
theorem j9_14_0_1_k16s_side : StarM .s7 9 16 (j9_14_0_1_k16s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 39, 54, 16∗`. -/
def j9_9_0_4_k16s : List (List ℕ) := [[0, 7, 5, 1, 8, 15, 13, 10, 12, 14, 11, 9, 2, 6, 3, 4], [0, 6, 8, 4, 5], [1, 7, 4, 9, 6], [2, 8, 5, 10, 7], [7, 14, 8], [3, 8, 13, 6, 10], [5, 11, 6], [6, 12, 7], [7, 3, 9], [11, 7, 13], [4, 10, 11], [8, 9, 10], [5, 12, 9], [8, 12, 11]]
theorem j9_9_0_4_k16s_dec : IsDecomp (edges .s7 9) j9_9_0_4_k16s := isDecomp_strip (by decide +kernel)
theorem j9_9_0_4_k16s_side : StarM .s7 9 16 (j9_9_0_4_k16s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 34, 57, 16∗`. -/
def j9_4_0_7_k16s : List (List ℕ) := [[0, 7, 5, 1, 8, 15, 13, 10, 12, 14, 11, 9, 2, 6, 3, 4], [0, 6, 8, 4, 5], [1, 7, 4, 9, 6], [7, 2, 8, 5, 9], [3, 8, 10, 6, 7], [5, 11, 7, 12, 6], [4, 10, 5, 12, 11], [7, 14, 8, 11, 10], [3, 9, 10], [7, 13, 8], [8, 12, 9], [6, 11, 13]]
theorem j9_4_0_7_k16s_dec : IsDecomp (edges .s7 9) j9_4_0_7_k16s := isDecomp_strip (by decide +kernel)
theorem j9_4_0_7_k16s_side : StarM .s7 9 16 (j9_4_0_7_k16s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 43, 57, 16∗`. -/
def j9_0_3_7_k16s : List (List ℕ) := [[0, 7, 5, 1, 8, 15, 13, 10, 12, 14, 11, 9, 2, 6, 3, 4], [0, 6, 8, 4, 5], [1, 7, 4, 9, 6], [7, 2, 8, 5, 9], [5, 10, 3, 7, 6], [3, 9, 12, 7, 8], [4, 10, 9, 8, 11], [5, 11, 13, 6, 12], [7, 11, 6, 10], [7, 13, 8, 14], [8, 12, 11, 10]]
theorem j9_0_3_7_k16s_dec : IsDecomp (edges .s7 9) j9_0_3_7_k16s := isDecomp_strip (by decide +kernel)
theorem j9_0_3_7_k16s_side : StarM .s7 9 16 (j9_0_3_7_k16s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 3, 411, 16∗`. -/
def j9_1_11_0_k16s : List (List ℕ) := [[0, 7, 5, 1, 8, 15, 13, 10, 12, 14, 11, 9, 2, 6, 3, 4], [0, 6, 8, 5], [1, 7, 9, 6], [2, 8, 10, 7], [4, 10, 3, 7], [3, 9, 4, 8], [4, 11, 5], [5, 12, 8, 9], [6, 13, 11, 7], [5, 10, 11, 6], [7, 13, 8, 14], [7, 12, 11, 8], [6, 12, 9, 10]]
theorem j9_1_11_0_k16s_dec : IsDecomp (edges .s7 9) j9_1_11_0_k16s := isDecomp_strip (by decide +kernel)
theorem j9_1_11_0_k16s_side : StarM .s7 9 16 (j9_1_11_0_k16s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 318, 16∗`. -/
def j10_18_0_0_k16s : List (List ℕ) := [[3, 4, 7, 1, 5, 8, 15, 13, 11, 10, 12, 14, 16, 9, 2, 6], [5, 10, 6], [0, 5, 4], [1, 6, 8], [0, 6, 7], [2, 8, 7], [7, 13, 10], [7, 3, 9], [6, 13, 9], [8, 14, 9], [7, 14, 11], [5, 12, 7], [3, 8, 10], [8, 13, 12], [4, 10, 9], [9, 5, 11], [9, 15, 12], [4, 11, 8], [6, 12, 11]]
theorem j10_18_0_0_k16s_dec : IsDecomp (edges .s7 10) j10_18_0_0_k16s := isDecomp_strip (by decide +kernel)
theorem j10_18_0_0_k16s_side : StarM .s7 10 16 (j10_18_0_0_k16s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 4, 510, 16∗`. -/
def j10_0_1_10_k16s : List (List ℕ) := [[5, 1, 8, 10, 12, 15, 13, 11, 14, 16, 9, 2, 6, 3, 4, 7], [0, 5, 6, 1, 7], [0, 6, 8, 5, 4], [7, 2, 8, 3, 9], [3, 10, 4, 8, 7], [4, 9, 12, 5, 11], [6, 13, 7, 11, 9], [5, 10, 13, 8, 9], [6, 11, 10, 7], [6, 12, 14, 9, 10], [8, 14, 7, 12, 11], [8, 15, 9, 13, 12]]
theorem j10_0_1_10_k16s_dec : IsDecomp (edges .s7 10) j10_0_1_10_k16s := isDecomp_strip (by decide +kernel)
theorem j10_0_1_10_k16s_side : StarM .s7 10 16 (j10_0_1_10_k16s.headD []) := by decide +kernel

/-- V Table 15: `J12 → 417, 16∗`. -/
def j12_0_17_0_k16s : List (List ℕ) := [[5, 8, 6, 3, 4, 11, 18, 16, 14, 17, 15, 13, 10, 12, 9, 7], [0, 6, 1, 7], [0, 5, 9, 4], [1, 8, 10, 5], [2, 8, 3, 9], [2, 7, 10, 6], [4, 10, 3, 7], [4, 8, 12, 5], [5, 11, 9, 6], [6, 13, 8, 7], [6, 12, 14, 11], [8, 14, 7, 11], [11, 12, 7, 13], [8, 15, 10, 9], [9, 14, 13, 16], [10, 16, 11, 17], [10, 14, 15, 11], [9, 15, 12, 13]]
theorem j12_0_17_0_k16s_dec : IsDecomp (edges .s7 12) j12_0_17_0_k16s := isDecomp_strip (by decide +kernel)
theorem j12_0_17_0_k16s_side : StarM .s7 12 16 (j12_0_17_0_k16s.headD []) := by decide +kernel

/-- V Table 15: `J13 → 515, 16∗`. -/
def j13_0_0_15_k16s : List (List ℕ) := [[5, 12, 19, 17, 15, 18, 16, 14, 10, 13, 11, 9, 6, 8, 4, 7], [0, 5, 1, 6, 7], [0, 6, 3, 9, 4], [1, 7, 9, 2, 8], [2, 7, 3, 10, 6], [3, 8, 10, 5, 4], [4, 10, 9, 5, 11], [5, 6, 13, 7, 8], [7, 14, 12, 11, 10], [8, 9, 12, 6, 11], [7, 12, 8, 14, 11], [8, 13, 16, 9, 15], [9, 14, 15, 12, 13], [10, 15, 16, 12, 17], [10, 16, 11, 18, 12], [13, 14, 17, 11, 15]]
theorem j13_0_0_15_k16s_dec : IsDecomp (edges .s7 13) j13_0_0_15_k16s := isDecomp_strip (by decide +kernel)
theorem j13_0_0_15_k16s_side : StarM .s7 13 16 (j13_0_0_15_k16s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 316, 5, 17∗`. -/
def j10_16_0_1_k17s : List (List ℕ) := [[0, 6, 2, 9, 16, 14, 11, 13, 15, 12, 10, 8, 1, 5, 7, 3, 4], [0, 5, 8, 2, 7], [1, 7, 6], [7, 14, 9], [8, 15, 9], [12, 8, 14], [3, 9, 10], [3, 8, 6], [4, 9, 5], [9, 13, 12], [6, 11, 9], [6, 13, 10], [5, 11, 10], [4, 10, 7], [7, 13, 8], [4, 11, 8], [7, 12, 11], [5, 12, 6]]
theorem j10_16_0_1_k17s_dec : IsDecomp (edges .s7 10) j10_16_0_1_k17s := isDecomp_strip (by decide +kernel)
theorem j10_16_0_1_k17s_side : StarM .s7 10 17 (j10_16_0_1_k17s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 3, 510, 17∗`. -/
def j10_1_0_10_k17s : List (List ℕ) := [[0, 6, 2, 9, 16, 14, 11, 13, 15, 12, 10, 8, 1, 5, 7, 3, 4], [0, 5, 6, 1, 7], [3, 10, 4, 8, 6], [4, 5, 8, 2, 7], [3, 9, 6, 7, 8], [4, 9, 11], [5, 12, 6, 10, 9], [5, 11, 8, 13, 10], [7, 13, 6, 11, 10], [7, 11, 12, 8, 9], [7, 12, 13, 9, 14], [9, 15, 8, 14, 12]]
theorem j10_1_0_10_k17s_dec : IsDecomp (edges .s7 10) j10_1_0_10_k17s := isDecomp_strip (by decide +kernel)
theorem j10_1_0_10_k17s_side : StarM .s7 10 17 (j10_1_0_10_k17s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 42, 59, 17∗`. -/
def j10_0_2_9_k17s : List (List ℕ) := [[0, 6, 2, 9, 16, 14, 11, 13, 15, 12, 10, 8, 1, 5, 7, 3, 4], [0, 5, 6, 1, 7], [3, 10, 4, 8, 6], [4, 5, 8, 2, 7], [3, 9, 6, 7, 8], [4, 9, 12, 5, 11], [7, 13, 6, 10, 9], [9, 14, 12, 6, 11], [5, 10, 13, 8, 9], [8, 14, 7, 11], [7, 12, 11, 10], [8, 15, 9, 13, 12]]
theorem j10_0_2_9_k17s_dec : IsDecomp (edges .s7 10) j10_0_2_9_k17s := isDecomp_strip (by decide +kernel)
theorem j10_0_2_9_k17s_side : StarM .s7 10 17 (j10_0_2_9_k17s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 37, 43, 54, 17∗`. -/
def j10_7_3_4_k17s : List (List ℕ) := [[0, 6, 2, 9, 16, 14, 11, 13, 15, 12, 10, 8, 1, 5, 7, 3, 4], [0, 5, 6, 1, 7], [3, 10, 4, 8, 6], [4, 5, 8, 2, 7], [3, 9, 6, 7, 8], [4, 9, 11], [5, 10, 6, 12], [5, 11, 10, 9], [7, 13, 10], [8, 13, 6, 11], [8, 15, 9], [7, 14, 9], [12, 8, 14], [9, 13, 12], [7, 12, 11]]
theorem j10_7_3_4_k17s_dec : IsDecomp (edges .s7 10) j10_7_3_4_k17s := isDecomp_strip (by decide +kernel)
theorem j10_7_3_4_k17s_side : StarM .s7 10 17 (j10_7_3_4_k17s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 32, 43, 57, 17∗`. -/
def j10_2_3_7_k17s : List (List ℕ) := [[0, 6, 2, 9, 16, 14, 11, 13, 15, 12, 10, 8, 1, 5, 7, 3, 4], [0, 5, 6, 1, 7], [3, 10, 4, 8, 6], [4, 5, 8, 2, 7], [3, 9, 6, 7, 8], [4, 9, 11], [5, 12, 6, 10, 9], [5, 11, 8, 13, 10], [7, 13, 6, 11, 10], [7, 14, 8, 9], [7, 12, 11], [9, 15, 8, 12], [12, 13, 9, 14]]
theorem j10_2_3_7_k17s_dec : IsDecomp (edges .s7 10) j10_2_3_7_k17s := isDecomp_strip (by decide +kernel)
theorem j10_2_3_7_k17s_side : StarM .s7 10 17 (j10_2_3_7_k17s.headD []) := by decide +kernel

/-- V Table 15: `J10 → 33, 411, 17∗`. -/
def j10_3_11_0_k17s : List (List ℕ) := [[0, 6, 2, 9, 16, 14, 11, 13, 15, 12, 10, 8, 1, 5, 7, 3, 4], [0, 5, 4, 7], [1, 7, 9, 6], [6, 7, 2, 8], [3, 8, 4, 10], [3, 9, 5, 6], [4, 9, 11], [5, 10, 6, 12], [5, 11, 7, 8], [6, 11, 10, 13], [7, 13, 8, 14], [7, 12, 9, 10], [8, 15, 9], [8, 12, 11], [12, 13, 9, 14]]
theorem j10_3_11_0_k17s_dec : IsDecomp (edges .s7 10) j10_3_11_0_k17s := isDecomp_strip (by decide +kernel)
theorem j10_3_11_0_k17s_side : StarM .s7 10 17 (j10_3_11_0_k17s.headD []) := by decide +kernel

/-- V Table 15: `J11 → 320, 17∗`. -/
def j11_20_0_0_k17s : List (List ℕ) := [[3, 10, 17, 15, 13, 16, 14, 12, 5, 11, 4, 9, 2, 7, 8, 1, 6], [0, 7, 4], [5, 1, 7], [0, 6, 5], [6, 2, 8], [7, 3, 9], [7, 12, 11], [3, 8, 4], [10, 6, 12], [7, 14, 10], [8, 15, 10], [5, 9, 8], [4, 10, 5], [9, 14, 13], [8, 14, 11], [9, 15, 12], [9, 16, 10], [6, 11, 9], [6, 13, 7], [8, 13, 12], [11, 10, 13]]
theorem j11_20_0_0_k17s_dec : IsDecomp (edges .s7 11) j11_20_0_0_k17s := isDecomp_strip (by decide +kernel)
theorem j11_20_0_0_k17s_side : StarM .s7 11 17 (j11_20_0_0_k17s.headD []) := by decide +kernel

/-- V Table 15: `J11 → 512, 17∗`. -/
def j11_0_0_12_k17s : List (List ℕ) := [[5, 1, 8, 6, 3, 10, 17, 15, 12, 14, 16, 13, 11, 4, 9, 2, 7], [0, 6, 1, 7, 4], [0, 5, 4, 3, 7], [2, 8, 10, 5, 6], [4, 10, 7, 11, 8], [5, 12, 9, 3, 8], [6, 13, 7, 8, 9], [7, 14, 8, 13, 9], [6, 10, 13, 12, 7], [9, 15, 8, 12, 11], [5, 11, 10, 16, 9], [10, 14, 11, 6, 12], [9, 14, 13, 15, 10]]
theorem j11_0_0_12_k17s_dec : IsDecomp (edges .s7 11) j11_0_0_12_k17s := isDecomp_strip (by decide +kernel)
theorem j11_0_0_12_k17s_side : StarM .s7 11 17 (j11_0_0_12_k17s.headD []) := by decide +kernel

/-- V Table 15: `J11 → 415, 17∗`. -/
def j11_0_15_0_k17s : List (List ℕ) := [[5, 1, 8, 6, 3, 10, 17, 15, 12, 14, 16, 13, 11, 4, 9, 2, 7], [0, 6, 1, 7], [0, 5, 8, 4], [2, 8, 9, 6], [3, 8, 7, 4], [4, 10, 6, 5], [5, 12, 10, 9], [6, 11, 7, 13], [7, 6, 12, 9], [3, 9, 14, 7], [8, 12, 7, 10], [5, 11, 14, 10], [8, 14, 13, 15], [9, 13, 8, 11], [9, 15, 10, 16], [10, 11, 12, 13]]
theorem j11_0_15_0_k17s_dec : IsDecomp (edges .s7 11) j11_0_15_0_k17s := isDecomp_strip (by decide +kernel)
theorem j11_0_15_0_k17s_side : StarM .s7 11 17 (j11_0_15_0_k17s.headD []) := by decide +kernel

end Alspach.JFW.Sof7
