module

public import Alspach.Sof7

@[expose] public section

/-!
# Strip S7: Table 14 (Lemma 72), k = 8..13 (generated from V's tables)

Every entry is kernel-checked (`checkCover`, SofCheck); the `k`-cycle is listed first.
Side conditions: `WinIn k 0 10` (Lemma 71, Table 13), `StarM` (Lemma 72, Table 14).
-/

namespace Alspach.JFW.Sof7

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofGlue

/-- V Table 15: `J6 → 38, 52, 8∗`. -/
def j6_8_0_2_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 6, 2, 8, 5], [1, 7, 8], [1, 6, 5], [2, 7, 9], [0, 7, 4], [3, 10, 4], [3, 8, 6], [4, 11, 5], [4, 9, 8], [3, 9, 5, 10, 7]]
theorem j6_8_0_2_k8s_dec : IsDecomp (edges .s7 6) j6_8_0_2_k8s := isDecomp_strip (by decide +kernel)
theorem j6_8_0_2_k8s_side : StarM .s7 6 8 (j6_8_0_2_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 33, 55, 8∗`. -/
def j6_3_0_5_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 8], [2, 7, 10, 5, 9], [4, 8, 2, 6, 5], [3, 10, 4], [5, 11, 4, 9, 8], [3, 8, 7]]
theorem j6_3_0_5_k8s_dec : IsDecomp (edges .s7 6) j6_3_0_5_k8s := isDecomp_strip (by decide +kernel)
theorem j6_3_0_5_k8s_side : StarM .s7 6 8 (j6_3_0_5_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 310, 4, 8∗`. -/
def j6_10_1_0_k8s : List (List ℕ) := [[6, 7, 10, 12, 5, 9, 11, 8], [0, 6, 5], [3, 8, 1, 6], [2, 9, 6], [3, 10, 4], [4, 11, 5], [0, 7, 4], [5, 1, 7], [5, 10, 8], [2, 8, 7], [4, 9, 8], [7, 3, 9]]
theorem j6_10_1_0_k8s_dec : IsDecomp (edges .s7 6) j6_10_1_0_k8s := isDecomp_strip (by decide +kernel)
theorem j6_10_1_0_k8s_side : StarM .s7 6 8 (j6_10_1_0_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 35, 4, 53, 8∗`. -/
def j6_5_1_3_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 8], [2, 7, 10, 5, 9], [2, 8, 5, 6], [3, 10, 4], [4, 11, 5], [4, 9, 8], [3, 8, 7]]
theorem j6_5_1_3_k8s_dec : IsDecomp (edges .s7 6) j6_5_1_3_k8s := isDecomp_strip (by decide +kernel)
theorem j6_5_1_3_k8s_side : StarM .s7 6 8 (j6_5_1_3_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 4, 56, 8∗`. -/
def j6_0_1_6_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 2, 8], [3, 7, 2, 9, 4], [4, 10, 3, 8, 5], [6, 5, 11, 4, 8], [7, 8, 9, 5, 10]]
theorem j6_0_1_6_k8s_dec : IsDecomp (edges .s7 6) j6_0_1_6_k8s := isDecomp_strip (by decide +kernel)
theorem j6_0_1_6_k8s_side : StarM .s7 6 8 (j6_0_1_6_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 32, 42, 54, 8∗`. -/
def j6_2_2_4_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 8], [3, 7, 2, 9, 4], [4, 8, 2, 6, 5], [3, 8, 7, 10], [4, 10, 5, 11], [5, 9, 8]]
theorem j6_2_2_4_k8s_dec : IsDecomp (edges .s7 6) j6_2_2_4_k8s := isDecomp_strip (by decide +kernel)
theorem j6_2_2_4_k8s_side : StarM .s7 6 8 (j6_2_2_4_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 36, 44, 8∗`. -/
def j6_6_4_0_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 5, 1, 7], [0, 6, 3, 4], [1, 6, 8], [2, 9, 5, 6], [2, 8, 7], [4, 10, 5, 11], [3, 10, 7], [4, 8, 5], [4, 9, 7], [3, 9, 8]]
theorem j6_6_4_0_k8s_dec : IsDecomp (edges .s7 6) j6_6_4_0_k8s := isDecomp_strip (by decide +kernel)
theorem j6_6_4_0_k8s_side : StarM .s7 6 8 (j6_6_4_0_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 3, 44, 53, 8∗`. -/
def j6_1_4_3_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 8], [3, 7, 2, 9, 4], [2, 8, 5, 6], [3, 8, 7, 10], [4, 10, 5, 11], [4, 8, 9, 5]]
theorem j6_1_4_3_k8s_dec : IsDecomp (edges .s7 6) j6_1_4_3_k8s := isDecomp_strip (by decide +kernel)
theorem j6_1_4_3_k8s_side : StarM .s7 6 8 (j6_1_4_3_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 46, 52, 8∗`. -/
def j6_0_6_2_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 2, 8], [2, 7, 8, 9], [5, 10, 3, 8], [3, 7, 10, 4], [4, 9, 5, 11], [6, 5, 4, 8]]
theorem j6_0_6_2_k8s_dec : IsDecomp (edges .s7 6) j6_0_6_2_k8s := isDecomp_strip (by decide +kernel)
theorem j6_0_6_2_k8s_side : StarM .s7 6 8 (j6_0_6_2_k8s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 32, 47, 8∗`. -/
def j6_2_7_0_k8s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 7], [0, 5, 1, 7], [0, 6, 3, 4], [1, 6, 8], [2, 9, 5, 6], [2, 8, 3, 7], [3, 9, 4, 10], [5, 11, 4, 8], [4, 5, 10, 7], [7, 8, 9]]
theorem j6_2_7_0_k8s_dec : IsDecomp (edges .s7 6) j6_2_7_0_k8s := isDecomp_strip (by decide +kernel)
theorem j6_2_7_0_k8s_side : StarM .s7 6 8 (j6_2_7_0_k8s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 312, 5, 8∗`. -/
def j7_12_0_1_k8s : List (List ℕ) := [[6, 13, 11, 8, 7, 10, 12, 9], [2, 8, 9], [4, 11, 6, 2, 7], [7, 3, 9], [5, 1, 7], [0, 6, 7], [0, 5, 4], [5, 12, 6], [9, 5, 11], [1, 6, 8], [3, 8, 4], [5, 10, 8], [3, 10, 6], [4, 10, 9]]
theorem j7_12_0_1_k8s_dec : IsDecomp (edges .s7 7) j7_12_0_1_k8s := isDecomp_strip (by decide +kernel)
theorem j7_12_0_1_k8s_side : StarM .s7 7 8 (j7_12_0_1_k8s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 49, 5, 8∗`. -/
def j7_0_9_1_k8s : List (List ℕ) := [[6, 13, 11, 9, 12, 10, 7, 8], [0, 6, 3, 7, 4], [0, 5, 1, 7], [1, 6, 2, 8], [2, 7, 6, 9], [3, 10, 5, 4], [8, 11, 4, 10], [3, 9, 4, 8], [5, 11, 6, 12], [5, 8, 9, 7], [5, 9, 10, 6]]
theorem j7_0_9_1_k8s_dec : IsDecomp (edges .s7 7) j7_0_9_1_k8s := isDecomp_strip (by decide +kernel)
theorem j7_0_9_1_k8s_side : StarM .s7 7 8 (j7_0_9_1_k8s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 316, 8∗`. -/
def j8_16_0_0_k8s : List (List ℕ) := [[8, 9, 12, 14, 7, 13, 10, 11], [3, 8, 6], [2, 8, 7], [3, 9, 4], [0, 6, 5], [0, 7, 4], [4, 11, 5], [1, 7, 6], [6, 11, 13], [7, 11, 9], [1, 8, 5], [2, 9, 6], [8, 4, 10], [5, 10, 9], [10, 6, 12], [5, 12, 7], [3, 10, 7]]
theorem j8_16_0_0_k8s_dec : IsDecomp (edges .s7 8) j8_16_0_0_k8s := isDecomp_strip (by decide +kernel)
theorem j8_16_0_0_k8s_side : StarM .s7 8 8 (j8_16_0_0_k8s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 3, 59, 8∗`. -/
def j8_1_0_9_k8s : List (List ℕ) := [[7, 14, 12, 10, 13, 11, 8, 9], [0, 7, 6, 3, 4], [5, 0, 6, 8, 7], [1, 6, 2, 8, 5], [1, 7, 4, 10, 8], [2, 7, 10, 3, 9], [3, 8, 4, 11, 7], [4, 9, 11, 6, 5], [5, 12, 6, 10, 9], [5, 11, 10], [6, 13, 7, 12, 9]]
theorem j8_1_0_9_k8s_dec : IsDecomp (edges .s7 8) j8_1_0_9_k8s := isDecomp_strip (by decide +kernel)
theorem j8_1_0_9_k8s_side : StarM .s7 8 8 (j8_1_0_9_k8s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 412, 8∗`. -/
def j8_0_12_0_k8s : List (List ℕ) := [[7, 14, 12, 10, 13, 11, 8, 9], [0, 7, 3, 4], [0, 6, 8, 5], [1, 6, 2, 8], [2, 7, 6, 9], [3, 10, 5, 6], [3, 9, 4, 8], [4, 11, 9, 5], [5, 11, 10, 7], [1, 7, 12, 5], [4, 10, 8, 7], [6, 11, 7, 13], [6, 12, 9, 10]]
theorem j8_0_12_0_k8s_dec : IsDecomp (edges .s7 8) j8_0_12_0_k8s := isDecomp_strip (by decide +kernel)
theorem j8_0_12_0_k8s_side : StarM .s7 8 8 (j8_0_12_0_k8s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 511, 8∗`. -/
def j9_0_0_11_k8s : List (List ℕ) := [[8, 15, 13, 11, 14, 12, 9, 10], [0, 7, 9, 3, 4], [5, 0, 6, 3, 7], [1, 7, 4, 8, 5], [1, 6, 9, 2, 8], [2, 7, 10, 5, 6], [3, 8, 11, 4, 10], [4, 9, 11, 12, 5], [6, 11, 5, 9, 8], [10, 6, 13, 7, 12], [6, 12, 8, 14, 7], [7, 11, 10, 13, 8]]
theorem j9_0_0_11_k8s_dec : IsDecomp (edges .s7 9) j9_0_0_11_k8s := isDecomp_strip (by decide +kernel)
theorem j9_0_0_11_k8s_side : StarM .s7 9 8 (j9_0_0_11_k8s.headD []) := by decide +kernel

/-- V Table 15: `J11 → 323, 8∗`. -/
def j11_23_0_0_k8s : List (List ℕ) := [[10, 17, 15, 13, 16, 14, 11, 12], [0, 7, 4], [0, 6, 5], [1, 8, 5], [3, 9, 4], [4, 10, 5], [5, 12, 7], [1, 7, 6], [2, 8, 7], [3, 8, 6], [6, 11, 10], [2, 9, 6], [11, 7, 13], [9, 5, 11], [3, 10, 7], [4, 11, 8], [9, 16, 10], [10, 14, 13], [7, 14, 9], [12, 8, 14], [6, 12, 13], [8, 13, 9], [9, 15, 12], [8, 15, 10]]
theorem j11_23_0_0_k8s_dec : IsDecomp (edges .s7 11) j11_23_0_0_k8s := isDecomp_strip (by decide +kernel)
theorem j11_23_0_0_k8s_side : StarM .s7 11 8 (j11_23_0_0_k8s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 310, 52, 9∗`. -/
def j7_10_0_2_k9s : List (List ℕ) := [[6, 13, 11, 9, 7, 10, 12, 5, 8], [1, 6, 10, 4, 5], [0, 6, 2, 7, 4], [1, 7, 8], [0, 5, 7], [3, 7, 6], [5, 10, 9], [6, 12, 9], [5, 11, 6], [2, 8, 9], [3, 9, 4], [3, 8, 10], [4, 11, 8]]
theorem j7_10_0_2_k9s_dec : IsDecomp (edges .s7 7) j7_10_0_2_k9s := isDecomp_strip (by decide +kernel)
theorem j7_10_0_2_k9s_side : StarM .s7 7 9 (j7_10_0_2_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 35, 55, 9∗`. -/
def j7_5_0_5_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 2, 7, 8], [2, 8, 10, 6, 9], [3, 10, 4], [3, 8, 11, 6, 7], [4, 11, 5], [4, 9, 8], [5, 12, 6], [5, 10, 9]]
theorem j7_5_0_5_k9s_dec : IsDecomp (edges .s7 7) j7_5_0_5_k9s := isDecomp_strip (by decide +kernel)
theorem j7_5_0_5_k9s_side : StarM .s7 7 9 (j7_5_0_5_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 58, 9∗`. -/
def j7_0_0_8_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 2, 7, 8], [2, 8, 10, 6, 9], [5, 10, 3, 7, 6], [4, 11, 6, 12, 5], [3, 8, 9, 10, 4], [4, 9, 5, 11, 8]]
theorem j7_0_0_8_k9s_dec : IsDecomp (edges .s7 7) j7_0_0_8_k9s := isDecomp_strip (by decide +kernel)
theorem j7_0_0_8_k9s_side : StarM .s7 7 9 (j7_0_0_8_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 312, 4, 9∗`. -/
def j7_12_1_0_k9s : List (List ℕ) := [[6, 13, 11, 9, 7, 10, 12, 5, 8], [5, 1, 7], [2, 7, 6], [3, 8, 7], [0, 7, 4], [0, 6, 5], [1, 6, 11, 8], [2, 8, 9], [3, 10, 6], [4, 11, 5], [8, 4, 10], [3, 9, 4], [6, 12, 9], [5, 10, 9]]
theorem j7_12_1_0_k9s_dec : IsDecomp (edges .s7 7) j7_12_1_0_k9s := isDecomp_strip (by decide +kernel)
theorem j7_12_1_0_k9s_side : StarM .s7 7 9 (j7_12_1_0_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 37, 4, 53, 9∗`. -/
def j7_7_1_3_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 5, 10, 8], [5, 11, 6, 12], [4, 9, 5], [6, 10, 9], [2, 8, 9], [3, 10, 4], [2, 7, 6], [3, 8, 7], [4, 11, 8]]
theorem j7_7_1_3_k9s_dec : IsDecomp (edges .s7 7) j7_7_1_3_k9s := isDecomp_strip (by decide +kernel)
theorem j7_7_1_3_k9s_side : StarM .s7 7 9 (j7_7_1_3_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 39, 42, 5, 9∗`. -/
def j7_9_2_1_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 2, 7], [4, 11, 5], [1, 6, 11, 8], [2, 8, 9], [5, 12, 6], [3, 8, 7], [8, 4, 10], [3, 9, 4], [7, 6, 9], [5, 10, 9], [3, 10, 6]]
theorem j7_9_2_1_k9s_dec : IsDecomp (edges .s7 7) j7_9_2_1_k9s := isDecomp_strip (by decide +kernel)
theorem j7_9_2_1_k9s_side : StarM .s7 7 9 (j7_9_2_1_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 34, 42, 54, 9∗`. -/
def j7_4_2_4_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 2, 7, 8], [2, 8, 11, 6, 9], [3, 10, 6, 7], [3, 8, 4], [4, 10, 5, 11], [5, 12, 6], [4, 9, 5], [8, 9, 10]]
theorem j7_4_2_4_k9s_dec : IsDecomp (edges .s7 7) j7_4_2_4_k9s := isDecomp_strip (by decide +kernel)
theorem j7_4_2_4_k9s_side : StarM .s7 7 9 (j7_4_2_4_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 3, 43, 55, 9∗`. -/
def j7_1_3_5_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 2, 7, 8], [2, 8, 10, 6, 9], [3, 8, 4, 10], [3, 7, 6, 5, 4], [5, 11, 6, 12], [5, 10, 9], [4, 9, 8, 11]]
theorem j7_1_3_5_k9s_dec : IsDecomp (edges .s7 7) j7_1_3_5_k9s := isDecomp_strip (by decide +kernel)
theorem j7_1_3_5_k9s_side : StarM .s7 7 9 (j7_1_3_5_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 38, 44, 9∗`. -/
def j7_8_4_0_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7], [0, 6, 3, 4], [1, 6, 10, 8], [2, 7, 6], [4, 10, 5], [3, 9, 10], [4, 9, 7], [5, 11, 6, 12], [4, 11, 8], [5, 9, 6], [2, 8, 9], [3, 8, 7]]
theorem j7_8_4_0_k9s_dec : IsDecomp (edges .s7 7) j7_8_4_0_k9s := isDecomp_strip (by decide +kernel)
theorem j7_8_4_0_k9s_side : StarM .s7 7 9 (j7_8_4_0_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 45, 54, 9∗`. -/
def j7_0_5_4_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 2, 7, 8], [3, 8, 2, 9, 4], [3, 10, 6, 7], [8, 11, 4, 10], [5, 11, 6, 12], [4, 8, 9, 5], [5, 10, 9, 6]]
theorem j7_0_5_4_k9s_dec : IsDecomp (edges .s7 7) j7_0_5_4_k9s := isDecomp_strip (by decide +kernel)
theorem j7_0_5_4_k9s_side : StarM .s7 7 9 (j7_0_5_4_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 32, 46, 52, 9∗`. -/
def j7_2_6_2_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 3, 9, 7], [1, 6, 2, 8], [2, 7, 6, 9], [3, 10, 5, 4], [3, 8, 7], [4, 9, 5, 11], [5, 12, 6], [8, 11, 6, 10], [4, 10, 9, 8]]
theorem j7_2_6_2_k9s_dec : IsDecomp (edges .s7 7) j7_2_6_2_k9s := isDecomp_strip (by decide +kernel)
theorem j7_2_6_2_k9s_side : StarM .s7 7 9 (j7_2_6_2_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 34, 47, 9∗`. -/
def j7_4_7_0_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7], [0, 6, 3, 4], [1, 6, 2, 8], [2, 7, 9], [3, 9, 6, 7], [3, 8, 10], [4, 10, 5], [4, 11, 8, 7], [5, 11, 6, 12], [5, 9, 10, 6], [4, 9, 8]]
theorem j7_4_7_0_k9s_dec : IsDecomp (edges .s7 7) j7_4_7_0_k9s := isDecomp_strip (by decide +kernel)
theorem j7_4_7_0_k9s_side : StarM .s7 7 9 (j7_4_7_0_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 3, 48, 5, 9∗`. -/
def j7_1_8_1_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7, 4], [0, 6, 3, 7], [1, 6, 2, 8], [2, 7, 9], [3, 10, 5, 4], [3, 9, 4, 8], [8, 11, 4, 10], [5, 11, 6, 12], [5, 9, 10, 6], [6, 7, 8, 9]]
theorem j7_1_8_1_k9s_dec : IsDecomp (edges .s7 7) j7_1_8_1_k9s := isDecomp_strip (by decide +kernel)
theorem j7_1_8_1_k9s_side : StarM .s7 7 9 (j7_1_8_1_k9s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 410, 9∗`. -/
def j7_0_10_0_k9s : List (List ℕ) := [[5, 8, 6, 13, 11, 9, 12, 10, 7], [0, 5, 1, 7], [0, 6, 3, 4], [1, 6, 2, 8], [2, 7, 3, 9], [3, 8, 4, 10], [4, 9, 5, 11], [4, 5, 6, 7], [5, 10, 6, 12], [7, 8, 10, 9], [6, 11, 8, 9]]
theorem j7_0_10_0_k9s_dec : IsDecomp (edges .s7 7) j7_0_10_0_k9s := isDecomp_strip (by decide +kernel)
theorem j7_0_10_0_k9s_side : StarM .s7 7 9 (j7_0_10_0_k9s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 314, 5, 9∗`. -/
def j8_14_0_1_k9s : List (List ℕ) := [[6, 13, 10, 12, 14, 7, 9, 11, 8], [0, 7, 4], [3, 9, 6], [3, 8, 4], [5, 0, 6, 12, 7], [3, 10, 7], [1, 7, 8], [1, 6, 5], [2, 8, 9], [2, 7, 6], [5, 12, 9], [4, 10, 9], [5, 10, 8], [4, 11, 5], [6, 11, 10], [11, 7, 13]]
theorem j8_14_0_1_k9s_dec : IsDecomp (edges .s7 8) j8_14_0_1_k9s := isDecomp_strip (by decide +kernel)
theorem j8_14_0_1_k9s_side : StarM .s7 8 9 (j8_14_0_1_k9s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 34, 57, 9∗`. -/
def j8_4_0_7_k9s : List (List ℕ) := [[6, 9, 7, 14, 12, 10, 13, 11, 8], [0, 6, 3, 7, 4], [0, 5, 7], [1, 6, 2, 8, 5], [1, 7, 2, 9, 8], [3, 10, 6, 5, 4], [3, 9, 11, 4, 8], [8, 7, 11, 5, 10], [4, 10, 9], [5, 12, 9], [7, 12, 6, 11, 10], [6, 13, 7]]
theorem j8_4_0_7_k9s_dec : IsDecomp (edges .s7 8) j8_4_0_7_k9s := isDecomp_strip (by decide +kernel)
theorem j8_4_0_7_k9s_side : StarM .s7 8 9 (j8_4_0_7_k9s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 318, 9∗`. -/
def j9_18_0_0_k9s : List (List ℕ) := [[8, 15, 13, 7, 14, 11, 9, 12, 10], [3, 9, 6], [4, 9, 8], [3, 8, 7], [0, 7, 4], [0, 6, 5], [6, 2, 8], [1, 8, 5], [1, 7, 6], [12, 8, 14], [2, 7, 9], [3, 10, 4], [5, 10, 9], [6, 13, 10], [8, 13, 11], [4, 11, 5], [6, 12, 11], [5, 12, 7], [7, 11, 10]]
theorem j9_18_0_0_k9s_dec : IsDecomp (edges .s7 9) j9_18_0_0_k9s := isDecomp_strip (by decide +kernel)
theorem j9_18_0_0_k9s_side : StarM .s7 9 9 (j9_18_0_0_k9s.headD []) := by decide +kernel

/-- V Table 15: `J12 → 325, 9∗`. -/
def j12_25_0_0_k9s : List (List ℕ) := [[11, 18, 16, 14, 12, 15, 17, 10, 13], [5, 1, 7], [0, 6, 7], [0, 5, 4], [1, 6, 8], [2, 9, 6], [7, 3, 9], [3, 10, 6], [3, 8, 4], [2, 8, 7], [4, 10, 9], [4, 11, 7], [5, 10, 8], [5, 11, 6], [5, 12, 9], [11, 17, 14], [9, 16, 13], [10, 16, 11], [6, 12, 13], [7, 12, 10], [8, 12, 11], [8, 13, 15], [7, 13, 14], [10, 15, 14], [8, 14, 9], [9, 15, 11]]
theorem j12_25_0_0_k9s_dec : IsDecomp (edges .s7 12) j12_25_0_0_k9s := isDecomp_strip (by decide +kernel)
theorem j12_25_0_0_k9s_side : StarM .s7 12 9 (j12_25_0_0_k9s.headD []) := by decide +kernel

/-- V Table 15: `J3 → 3, 42, 10∗`. -/
def j3_1_2_0_k10s : List (List ℕ) := [[0, 5, 1, 7, 9, 2, 8, 6, 3, 4], [1, 6, 5, 8], [0, 6, 2, 7], [5, 4, 7]]
theorem j3_1_2_0_k10s_dec : IsDecomp (edges .s7 3) j3_1_2_0_k10s := isDecomp_strip (by decide +kernel)
theorem j3_1_2_0_k10s_side : StarM .s7 3 10 (j3_1_2_0_k10s.headD []) := by decide +kernel

/-- V Table 15: `J4 → 36, 10∗`. -/
def j4_6_0_0_k10s : List (List ℕ) := [[5, 4, 3, 10, 8, 2, 9, 6, 1, 7], [0, 7, 4], [2, 7, 6], [7, 3, 9], [0, 6, 5], [1, 8, 5], [3, 8, 6]]
theorem j4_6_0_0_k10s_dec : IsDecomp (edges .s7 4) j4_6_0_0_k10s := isDecomp_strip (by decide +kernel)
theorem j4_6_0_0_k10s_side : StarM .s7 4 10 (j4_6_0_0_k10s.headD []) := by decide +kernel

/-- V Table 15: `J5 → 55, 10∗`. -/
def j5_0_0_5_k10s : List (List ℕ) := [[5, 6, 3, 4, 11, 9, 2, 8, 10, 7], [0, 5, 1, 7, 4], [0, 6, 1, 8, 7], [4, 10, 3, 8, 5], [2, 7, 3, 9, 6], [6, 7, 9, 4, 8]]
theorem j5_0_0_5_k10s_dec : IsDecomp (edges .s7 5) j5_0_0_5_k10s := isDecomp_strip (by decide +kernel)
theorem j5_0_0_5_k10s_side : StarM .s7 5 10 (j5_0_0_5_k10s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 48, 10∗`. -/
def j6_0_8_0_k10s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 6, 3, 4, 7], [0, 5, 1, 7], [0, 6, 5, 4], [1, 6, 2, 8], [2, 7, 3, 9], [3, 8, 4, 10], [4, 9, 5, 11], [6, 7, 9, 8], [5, 10, 7, 8]]
theorem j6_0_8_0_k10s_dec : IsDecomp (edges .s7 6) j6_0_8_0_k10s := isDecomp_strip (by decide +kernel)
theorem j6_0_8_0_k10s_side : StarM .s7 6 10 (j6_0_8_0_k10s.headD []) := by decide +kernel

/-- V Table 15: `J5 → 38, 11∗`. -/
def j5_8_0_0_k11s : List (List ℕ) := [[3, 10, 7, 2, 9, 11, 4, 5, 8, 1, 6], [5, 1, 7], [0, 6, 5], [0, 7, 4], [3, 9, 4], [8, 4, 10], [7, 6, 9], [6, 2, 8], [3, 8, 7]]
theorem j5_8_0_0_k11s_dec : IsDecomp (edges .s7 5) j5_8_0_0_k11s := isDecomp_strip (by decide +kernel)
theorem j5_8_0_0_k11s_side : StarM .s7 5 11 (j5_8_0_0_k11s.headD []) := by decide +kernel

/-- V Table 15: `J5 → 46, 11∗`. -/
def j5_0_6_0_k11s : List (List ℕ) := [[5, 1, 6, 3, 4, 11, 9, 2, 8, 10, 7], [0, 5, 4, 7], [0, 6, 8, 4], [1, 7, 3, 8], [2, 7, 9, 6], [3, 9, 4, 10], [5, 6, 7, 8]]
theorem j5_0_6_0_k11s_dec : IsDecomp (edges .s7 5) j5_0_6_0_k11s := isDecomp_strip (by decide +kernel)
theorem j5_0_6_0_k11s_side : StarM .s7 5 11 (j5_0_6_0_k11s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 32, 55, 11∗`. -/
def j6_2_0_5_k11s : List (List ℕ) := [[5, 12, 10, 8, 11, 9, 2, 6, 3, 4, 7], [0, 5, 1, 8, 4], [0, 6, 8, 9, 7], [1, 7, 6], [5, 11, 4, 9, 6], [4, 10, 5], [5, 9, 3, 7, 8], [2, 8, 3, 10, 7]]
theorem j6_2_0_5_k11s_dec : IsDecomp (edges .s7 6) j6_2_0_5_k11s := isDecomp_strip (by decide +kernel)
theorem j6_2_0_5_k11s_side : StarM .s7 6 11 (j6_2_0_5_k11s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 59, 11∗`. -/
def j8_0_0_9_k11s : List (List ℕ) := [[5, 4, 8, 6, 9, 11, 13, 10, 12, 14, 7], [0, 5, 8, 1, 7], [0, 6, 3, 7, 4], [1, 6, 2, 9, 5], [7, 2, 8, 10, 9], [3, 9, 8, 7, 10], [3, 8, 11, 10, 4], [4, 9, 12, 6, 11], [5, 11, 7, 13, 6], [6, 10, 5, 12, 7]]
theorem j8_0_0_9_k11s_dec : IsDecomp (edges .s7 8) j8_0_0_9_k11s := isDecomp_strip (by decide +kernel)
theorem j8_0_0_9_k11s_side : StarM .s7 8 11 (j8_0_0_9_k11s.headD []) := by decide +kernel

/-- V Table 15: `J5 → 3, 45, 12∗`. -/
def j5_1_5_0_k12s : List (List ℕ) := [[0, 7, 5, 1, 8, 10, 3, 6, 2, 9, 11, 4], [0, 6, 8, 5], [1, 7, 9, 6], [2, 8, 3, 7], [3, 9, 4], [4, 5, 6, 7], [4, 10, 7, 8]]
theorem j5_1_5_0_k12s_dec : IsDecomp (edges .s7 5) j5_1_5_0_k12s := isDecomp_strip (by decide +kernel)
theorem j5_1_5_0_k12s_side : StarM .s7 5 12 (j5_1_5_0_k12s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 310, 12∗`. -/
def j6_10_0_0_k12s : List (List ℕ) := [[5, 12, 10, 3, 6, 2, 9, 4, 11, 8, 1, 7], [0, 5, 4], [1, 6, 5], [9, 5, 11], [0, 6, 7], [2, 8, 7], [5, 10, 8], [4, 10, 7], [3, 8, 4], [6, 9, 8], [7, 3, 9]]
theorem j6_10_0_0_k12s_dec : IsDecomp (edges .s7 6) j6_10_0_0_k12s := isDecomp_strip (by decide +kernel)
theorem j6_10_0_0_k12s_side : StarM .s7 6 12 (j6_10_0_0_k12s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 56, 12∗`. -/
def j6_0_0_6_k12s : List (List ℕ) := [[5, 12, 10, 3, 4, 11, 9, 2, 6, 8, 1, 7], [0, 5, 1, 6, 7], [0, 6, 3, 7, 4], [7, 2, 8, 5, 9], [8, 3, 9, 4, 10], [4, 8, 9, 6, 5], [7, 8, 11, 5, 10]]
theorem j6_0_0_6_k12s_dec : IsDecomp (edges .s7 6) j6_0_0_6_k12s := isDecomp_strip (by decide +kernel)
theorem j6_0_0_6_k12s_side : StarM .s7 6 12 (j6_0_0_6_k12s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 411, 12∗`. -/
def j8_0_11_0_k12s : List (List ℕ) := [[5, 4, 3, 6, 8, 10, 13, 11, 9, 12, 14, 7], [0, 6, 1, 7], [0, 5, 8, 4], [1, 8, 11, 5], [2, 8, 3, 9], [2, 7, 9, 6], [3, 10, 6, 7], [5, 12, 10, 9], [6, 12, 7, 13], [5, 10, 11, 6], [4, 10, 7, 11], [4, 9, 8, 7]]
theorem j8_0_11_0_k12s_dec : IsDecomp (edges .s7 8) j8_0_11_0_k12s := isDecomp_strip (by decide +kernel)
theorem j8_0_11_0_k12s_side : StarM .s7 8 12 (j8_0_11_0_k12s.headD []) := by decide +kernel

/-- V Table 15: `J6 → 33, 54, 13∗`. -/
def j6_3_0_4_k13s : List (List ℕ) := [[0, 7, 5, 12, 10, 3, 8, 1, 6, 2, 9, 11, 4], [0, 6, 7, 1, 5], [3, 4, 7, 8, 6], [2, 8, 5, 10, 7], [7, 3, 9], [4, 10, 8, 11, 5], [4, 9, 8], [5, 9, 6]]
theorem j6_3_0_4_k13s_dec : IsDecomp (edges .s7 6) j6_3_0_4_k13s := isDecomp_strip (by decide +kernel)
theorem j6_3_0_4_k13s_side : StarM .s7 6 13 (j6_3_0_4_k13s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 312, 13∗`. -/
def j7_12_0_0_k13s : List (List ℕ) := [[3, 4, 10, 9, 12, 5, 1, 7, 2, 8, 11, 13, 6], [0, 5, 4], [10, 6, 12], [3, 10, 7], [5, 10, 8], [0, 6, 7], [1, 6, 8], [2, 9, 6], [4, 9, 11], [5, 11, 6], [5, 9, 7], [3, 9, 8], [4, 8, 7]]
theorem j7_12_0_0_k13s_dec : IsDecomp (edges .s7 7) j7_12_0_0_k13s := isDecomp_strip (by decide +kernel)
theorem j7_12_0_0_k13s_side : StarM .s7 7 13 (j7_12_0_0_k13s.headD []) := by decide +kernel

/-- V Table 15: `J7 → 49, 13∗`. -/
def j7_0_9_0_k13s : List (List ℕ) := [[3, 4, 7, 1, 5, 12, 10, 8, 2, 9, 11, 13, 6], [0, 7, 5, 4], [0, 6, 8, 5], [1, 6, 9, 8], [2, 7, 10, 6], [7, 3, 10, 9], [4, 10, 5, 11], [5, 9, 12, 6], [3, 9, 4, 8], [6, 11, 8, 7]]
theorem j7_0_9_0_k13s_dec : IsDecomp (edges .s7 7) j7_0_9_0_k13s := isDecomp_strip (by decide +kernel)
theorem j7_0_9_0_k13s_side : StarM .s7 7 13 (j7_0_9_0_k13s.headD []) := by decide +kernel

/-- V Table 15: `J8 → 3, 58, 13∗`. -/
def j8_1_0_8_k13s : List (List ℕ) := [[5, 4, 3, 6, 8, 2, 9, 11, 13, 10, 12, 14, 7], [0, 6, 1, 7, 4], [0, 5, 1, 8, 7], [2, 7, 9, 5, 6], [3, 9, 6, 10, 7], [3, 8, 9, 4, 10], [6, 13, 7], [5, 12, 6, 11, 8], [9, 10, 11, 7, 12], [8, 4, 11, 5, 10]]
theorem j8_1_0_8_k13s_dec : IsDecomp (edges .s7 8) j8_1_0_8_k13s := isDecomp_strip (by decide +kernel)
theorem j8_1_0_8_k13s_side : StarM .s7 8 13 (j8_1_0_8_k13s.headD []) := by decide +kernel

/-- V Table 15: `J9 → 510, 13∗`. -/
def j9_0_0_10_k13s : List (List ℕ) := [[5, 9, 11, 14, 12, 10, 13, 15, 8, 6, 3, 4, 7], [0, 6, 1, 5, 4], [0, 5, 8, 1, 7], [2, 9, 12, 5, 6], [7, 2, 8, 10, 9], [3, 10, 4, 8, 7], [3, 9, 6, 11, 8], [4, 9, 8, 13, 11], [7, 12, 11, 5, 10], [6, 13, 7, 11, 10], [6, 12, 8, 14, 7]]
theorem j9_0_0_10_k13s_dec : IsDecomp (edges .s7 9) j9_0_0_10_k13s := isDecomp_strip (by decide +kernel)
theorem j9_0_0_10_k13s_side : StarM .s7 9 13 (j9_0_0_10_k13s.headD []) := by decide +kernel

end Alspach.JFW.Sof7
