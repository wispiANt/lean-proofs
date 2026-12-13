module

public import Alspach.SofGlue

@[expose] public section

/-!
# Strip S8 (`S = {1,...,8}`): the `J_n` entries of V Tables 16-18

Generated from V's tables (duplicate rows dropped). Every entry is kernel-checked
(`checkCover`); the `k`-cycle is listed first. Side conditions: `WinIn k x (x+9)` (Lemma 77: the
`k`-cycle of `J_x` lies on `{x, …, x+8}`, all of `J_x` right of `x`; V says `{n, …, n+9}`), `StarM` (Lemma 78 table).
-/

namespace Alspach.JFW.Sof8

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofGlue

/-- V Table 18: `J1 → 42`. -/
def j1_44 : List (List ℕ) := [[0, 5, 8, 7], [5, 9, 1, 7]]
theorem j1_44_dec : IsDecomp (edges .s8 1) j1_44 := isDecomp_strip (by decide +kernel)
theorem j1_44_len : j1_44.map List.length = [4, 4] := rfl

/-- V Table 18: `J1 → 3, 5`. -/
def j1_35 : List (List ℕ) := [[0, 5, 7], [7, 1, 9, 5, 8]]
theorem j1_35_dec : IsDecomp (edges .s8 1) j1_35 := isDecomp_strip (by decide +kernel)
theorem j1_35_len : j1_35.map List.length = [3, 5] := rfl

/-- V Table 18: `J2 → 34, 4`. -/
def j2_33334 : List (List ℕ) := [[0, 5, 7], [1, 6, 9], [7, 1, 8], [6, 10, 2, 8], [5, 9, 8]]
theorem j2_33334_dec : IsDecomp (edges .s8 2) j2_33334 := isDecomp_strip (by decide +kernel)
theorem j2_33334_len : j2_33334.map List.length = [3, 3, 3, 4, 3] := rfl

/-- V Table 18: `J3 → 4, 54`. -/
def j3_45555 : List (List ℕ) := [[0, 5, 9, 8, 7], [1, 8, 6, 9], [1, 6, 10, 2, 7], [5, 8, 2, 9, 7], [9, 3, 11, 7, 10]]
theorem j3_45555_dec : IsDecomp (edges .s8 3) j3_45555 := isDecomp_strip (by decide +kernel)
theorem j3_45555_len : j3_45555.map List.length = [5, 4, 5, 5, 5] := rfl

/-- V Table 18: `J4 → 39, 5`. -/
def j4_3333333335 : List (List ℕ) := [[0, 5, 7], [1, 6, 9], [6, 10, 4, 12, 8], [7, 11, 10], [7, 1, 8], [2, 8, 10], [2, 7, 9], [3, 8, 11], [9, 3, 10], [5, 9, 8]]
theorem j4_3333333335_dec : IsDecomp (edges .s8 4) j4_3333333335 := isDecomp_strip (by decide +kernel)
theorem j4_3333333335_len : j4_3333333335.map List.length = [3, 3, 5, 3, 3, 3, 3, 3, 3, 3] := rfl

/-- V Table 18: `J5 → 58`. -/
def j5_55555555 : List (List ℕ) := [[0, 5, 9, 8, 7], [1, 8, 10, 6, 9], [5, 8, 6, 1, 7], [2, 8, 3, 9, 10], [2, 7, 11, 4, 9], [7, 10, 3, 11, 9], [10, 4, 12, 8, 11], [11, 5, 13, 9, 12]]
theorem j5_55555555_dec : IsDecomp (edges .s8 5) j5_55555555 := isDecomp_strip (by decide +kernel)
theorem j5_55555555_len : j5_55555555.map List.length = [5, 5, 5, 5, 5, 5, 5, 5] := rfl

/-- V Table 18: `J5 → 312, 4`. -/
def j5_3333333333334 : List (List ℕ) := [[0, 5, 7], [1, 6, 8], [5, 13, 9], [6, 10, 4, 9], [7, 11, 10], [7, 2, 8], [1, 7, 9], [8, 12, 9], [4, 11, 12], [5, 11, 8], [3, 9, 11], [3, 8, 10], [2, 9, 10]]
theorem j5_3333333333334_dec : IsDecomp (edges .s8 5) j5_3333333333334 := isDecomp_strip (by decide +kernel)
theorem j5_3333333333334_len : j5_3333333333334.map List.length = [3, 3, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3] := rfl

/-- V Table 18: `J6 → 316`. -/
def j6_3333333333333333 : List (List ℕ) := [[0, 5, 7], [1, 6, 8], [5, 13, 9], [6, 12, 9], [3, 9, 11], [8, 2, 9], [1, 7, 9], [9, 4, 10], [6, 14, 10], [5, 12, 8], [7, 11, 8], [2, 7, 10], [3, 8, 10], [10, 5, 11], [4, 11, 12], [10, 13, 12]]
theorem j6_3333333333333333_dec : IsDecomp (edges .s8 6) j6_3333333333333333 := isDecomp_strip (by decide +kernel)
theorem j6_3333333333333333_len : j6_3333333333333333.map List.length = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := rfl

/-- V Table 18: `J9 → 324`. -/
def j9_333333333333333333333333 : List (List ℕ) := [[0, 5, 7], [1, 6, 9], [7, 1, 8], [8, 2, 9], [2, 7, 10], [9, 17, 13], [4, 10, 12], [4, 9, 11], [3, 8, 11], [9, 3, 10], [10, 5, 11], [5, 13, 8], [5, 12, 9], [12, 16, 13], [8, 15, 16], [13, 15, 14], [7, 13, 11], [6, 13, 10], [7, 15, 9], [7, 12, 14], [6, 12, 8], [8, 14, 10], [6, 11, 14], [11, 15, 12]]
theorem j9_333333333333333333333333_dec : IsDecomp (edges .s8 9) j9_333333333333333333333333 := isDecomp_strip (by decide +kernel)
theorem j9_333333333333333333333333_len : j9_333333333333333333333333.map List.length = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] := rfl

/-- V Table 18: `J3 → 36, 6`. -/
def j3_333333_k6 : List (List ℕ) := [[7, 11, 3, 9, 5, 8], [0, 5, 7], [1, 7, 9], [1, 6, 8], [2, 7, 10], [6, 10, 9], [8, 2, 9]]
theorem j3_333333_k6_dec : IsDecomp (edges .s8 3) j3_333333_k6 := isDecomp_strip (by decide +kernel)
theorem j3_333333_k6_side : WinIn 6 3 12 (j3_333333_k6.headD []) := by decide +kernel

/-- V Table 18: `J3 → 3, 53, 6`. -/
def j3_3555_k6 : List (List ℕ) := [[7, 11, 3, 9, 5, 8], [0, 5, 7], [1, 7, 2, 10, 9], [1, 6, 9, 2, 8], [6, 10, 7, 9, 8]]
theorem j3_3555_k6_dec : IsDecomp (edges .s8 3) j3_3555_k6 := isDecomp_strip (by decide +kernel)
theorem j3_3555_k6_side : WinIn 6 3 12 (j3_3555_k6.headD []) := by decide +kernel

/-- V Table 18: `J3 → 33, 4, 5, 6`. -/
def j3_33345_k6 : List (List ℕ) := [[7, 11, 3, 9, 5, 8], [0, 5, 7], [1, 7, 2, 8, 9], [1, 6, 8], [6, 10, 2, 9], [7, 10, 9]]
theorem j3_33345_k6_dec : IsDecomp (edges .s8 3) j3_33345_k6 := isDecomp_strip (by decide +kernel)
theorem j3_33345_k6_side : WinIn 6 3 12 (j3_33345_k6.headD []) := by decide +kernel

/-- V Table 18: `J3 → 42, 52, 6`. -/
def j3_4455_k6 : List (List ℕ) := [[5, 8, 9, 3, 11, 7], [0, 5, 9, 1, 7], [1, 6, 9, 2, 8], [2, 7, 9, 10], [7, 10, 6, 8]]
theorem j3_4455_k6_dec : IsDecomp (edges .s8 3) j3_4455_k6 := isDecomp_strip (by decide +kernel)
theorem j3_4455_k6_side : WinIn 6 3 12 (j3_4455_k6.headD []) := by decide +kernel

/-- V Table 18: `J3 → 32, 43, 6`. -/
def j3_33444_k6 : List (List ℕ) := [[7, 11, 3, 9, 5, 8], [0, 5, 7], [1, 7, 2, 9], [1, 6, 8], [6, 10, 7, 9], [8, 2, 10, 9]]
theorem j3_33444_k6_dec : IsDecomp (edges .s8 3) j3_33444_k6 := isDecomp_strip (by decide +kernel)
theorem j3_33444_k6_side : WinIn 6 3 12 (j3_33444_k6.headD []) := by decide +kernel

/-- V Table 18: `J5 → 4, 56, 6`. -/
def j5_4555555_k6 : List (List ℕ) := [[7, 10, 6, 9, 5, 8], [1, 8, 9, 11, 7], [1, 6, 8, 10, 9], [2, 9, 3, 10], [0, 5, 13, 9, 7], [3, 8, 12, 4, 11], [5, 11, 8, 2, 7], [10, 4, 9, 12, 11]]
theorem j5_4555555_k6_dec : IsDecomp (edges .s8 5) j5_4555555_k6 := isDecomp_strip (by decide +kernel)
theorem j5_4555555_k6_side : WinIn 6 5 14 (j5_4555555_k6.headD []) := by decide +kernel

/-- V Table 18: `J6 → 314, 6`. -/
def j6_33333333333333_k6 : List (List ℕ) := [[7, 11, 12, 13, 10, 8], [1, 7, 9], [2, 7, 10], [0, 5, 7], [3, 8, 11], [10, 5, 11], [4, 9, 11], [5, 13, 9], [6, 12, 9], [1, 6, 8], [9, 3, 10], [8, 2, 9], [6, 14, 10], [5, 12, 8], [4, 10, 12]]
theorem j6_33333333333333_k6_dec : IsDecomp (edges .s8 6) j6_33333333333333_k6 := isDecomp_strip (by decide +kernel)
theorem j6_33333333333333_k6_side : WinIn 6 6 15 (j6_33333333333333_k6.headD []) := by decide +kernel

/-- V Table 18: `J3 → 34, 5, 7`. -/
def j3_33335_k7 : List (List ℕ) := [[6, 10, 7, 11, 3, 9, 8], [0, 5, 7], [5, 9, 6, 1, 8], [1, 7, 9], [7, 2, 8], [2, 9, 10]]
theorem j3_33335_k7_dec : IsDecomp (edges .s8 3) j3_33335_k7 := isDecomp_strip (by decide +kernel)
theorem j3_33335_k7_side : WinIn 7 3 12 (j3_33335_k7.headD []) := by decide +kernel

/-- V Table 18: `J3 → 33, 42, 7`. -/
def j3_33344_k7 : List (List ℕ) := [[6, 10, 7, 11, 3, 9, 8], [0, 5, 7], [1, 6, 9, 7], [2, 9, 10], [5, 9, 1, 8], [7, 2, 8]]
theorem j3_33344_k7_dec : IsDecomp (edges .s8 3) j3_33344_k7 := isDecomp_strip (by decide +kernel)
theorem j3_33344_k7_side : WinIn 7 3 12 (j3_33344_k7.headD []) := by decide +kernel

/-- V Table 18: `J3 → 43, 5, 7`. -/
def j3_4445_k7 : List (List ℕ) := [[6, 10, 7, 11, 3, 9, 8], [0, 5, 8, 7], [1, 8, 2, 10, 9], [1, 6, 9, 7], [5, 9, 2, 7]]
theorem j3_4445_k7_dec : IsDecomp (edges .s8 3) j3_4445_k7 := isDecomp_strip (by decide +kernel)
theorem j3_4445_k7_side : WinIn 7 3 12 (j3_4445_k7.headD []) := by decide +kernel

/-- V Table 18: `J4 → 55, 7`. -/
def j4_55555_k7 : List (List ℕ) := [[7, 9, 6, 10, 4, 12, 8], [0, 5, 8, 1, 7], [1, 6, 8, 2, 9], [5, 9, 10, 2, 7], [7, 11, 8, 3, 10], [8, 10, 11, 3, 9]]
theorem j4_55555_k7_dec : IsDecomp (edges .s8 4) j4_55555_k7 := isDecomp_strip (by decide +kernel)
theorem j4_55555_k7_side : WinIn 7 4 13 (j4_55555_k7.headD []) := by decide +kernel

/-- V Table 18: `J5 → 311, 7`. -/
def j5_33333333333_k7 : List (List ℕ) := [[7, 11, 10, 6, 9, 12, 8], [1, 6, 8], [2, 7, 10], [1, 7, 9], [0, 5, 7], [3, 8, 10], [9, 4, 10], [4, 11, 12], [8, 2, 9], [5, 11, 8], [3, 9, 11], [5, 13, 9]]
theorem j5_33333333333_k7_dec : IsDecomp (edges .s8 5) j5_33333333333_k7 := isDecomp_strip (by decide +kernel)
theorem j5_33333333333_k7_side : WinIn 7 5 14 (j5_33333333333_k7.headD []) := by decide +kernel

/-- V Table 18: `J3 → 32, 52, 8`. -/
def j3_3355_k8 : List (List ℕ) := [[5, 9, 3, 11, 7, 10, 6, 8], [0, 5, 7], [1, 7, 2, 8, 9], [7, 9, 6, 1, 8], [2, 9, 10]]
theorem j3_3355_k8_dec : IsDecomp (edges .s8 3) j3_3355_k8 := isDecomp_strip (by decide +kernel)
theorem j3_3355_k8_side : WinIn 8 3 12 (j3_3355_k8.headD []) := by decide +kernel

/-- V Table 18: `J3 → 34, 4, 8`. -/
def j3_33334_k8 : List (List ℕ) := [[5, 9, 3, 11, 7, 10, 6, 8], [0, 5, 7], [1, 8, 9], [1, 6, 9, 7], [7, 2, 8], [2, 9, 10]]
theorem j3_33334_k8_dec : IsDecomp (edges .s8 3) j3_33334_k8 := isDecomp_strip (by decide +kernel)
theorem j3_33334_k8_side : WinIn 8 3 12 (j3_33334_k8.headD []) := by decide +kernel

/-- V Table 18: `J3 → 3, 42, 5, 8`. -/
def j3_3445_k8 : List (List ℕ) := [[5, 9, 3, 11, 7, 10, 6, 8], [0, 5, 7], [7, 1, 9, 8], [1, 6, 9, 2, 8], [2, 7, 9, 10]]
theorem j3_3445_k8_dec : IsDecomp (edges .s8 3) j3_3445_k8 := isDecomp_strip (by decide +kernel)
theorem j3_3445_k8_side : WinIn 8 3 12 (j3_3445_k8.headD []) := by decide +kernel

/-- V Table 18: `J3 → 44, 8`. -/
def j3_4444_k8 : List (List ℕ) := [[5, 8, 6, 10, 9, 3, 11, 7], [0, 5, 9, 7], [1, 7, 2, 9], [1, 6, 9, 8], [7, 10, 2, 8]]
theorem j3_4444_k8_dec : IsDecomp (edges .s8 3) j3_4444_k8 := isDecomp_strip (by decide +kernel)
theorem j3_4444_k8_side : WinIn 8 3 12 (j3_4444_k8.headD []) := by decide +kernel

/-- V Table 18: `J4 → 38, 8`. -/
def j4_33333333_k8 : List (List ℕ) := [[5, 9, 7, 11, 10, 4, 12, 8], [0, 5, 7], [1, 6, 9], [2, 7, 10], [7, 1, 8], [8, 2, 9], [3, 8, 11], [9, 3, 10], [6, 10, 8]]
theorem j4_33333333_k8_dec : IsDecomp (edges .s8 4) j4_33333333_k8 := isDecomp_strip (by decide +kernel)
theorem j4_33333333_k8_side : WinIn 8 4 13 (j4_33333333_k8.headD []) := by decide +kernel

/-- V Table 18: `J4 → 4, 54, 8`. -/
def j4_45555_k8 : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 7], [0, 5, 8, 1, 7], [1, 6, 8, 2, 9], [2, 7, 9, 10], [7, 11, 8, 3, 10], [8, 10, 11, 3, 9]]
theorem j4_45555_k8_dec : IsDecomp (edges .s8 4) j4_45555_k8 := isDecomp_strip (by decide +kernel)
theorem j4_45555_k8_side : WinIn 8 4 13 (j4_45555_k8.headD []) := by decide +kernel

/-- V Table 18: `J6 → 58, 8`. -/
def j6_55555555_k8 : List (List ℕ) := [[7, 11, 12, 13, 10, 9, 6, 8], [0, 5, 8, 1, 7], [5, 10, 11, 3, 9], [1, 6, 10, 2, 9], [4, 9, 13, 5, 12], [5, 11, 8, 9, 7], [2, 7, 10, 3, 8], [4, 11, 9, 12, 10], [8, 12, 6, 14, 10]]
theorem j6_55555555_k8_dec : IsDecomp (edges .s8 6) j6_55555555_k8 := isDecomp_strip (by decide +kernel)
theorem j6_55555555_k8_side : WinIn 8 6 15 (j6_55555555_k8.headD []) := by decide +kernel

/-- V Table 18: `J7 → 316, 8`. -/
def j7_3333333333333333_k8 : List (List ℕ) := [[7, 15, 11, 12, 13, 14, 10, 8], [0, 5, 7], [6, 13, 9], [8, 2, 9], [9, 3, 10], [4, 9, 12], [1, 7, 9], [5, 11, 9], [1, 6, 8], [6, 11, 14], [2, 7, 10], [3, 8, 11], [6, 12, 10], [5, 12, 8], [5, 10, 13], [10, 4, 11], [7, 13, 11]]
theorem j7_3333333333333333_k8_dec : IsDecomp (edges .s8 7) j7_3333333333333333_k8 := isDecomp_strip (by decide +kernel)
theorem j7_3333333333333333_k8_side : WinIn 8 7 16 (j7_3333333333333333_k8.headD []) := by decide +kernel

/-- V Table 18: `J4 → 42, 53, 9∗`. -/
def j4_44555_k9s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 11, 7], [0, 5, 8, 1, 7], [1, 6, 8, 2, 9], [7, 2, 10, 9, 8], [3, 8, 10, 11], [7, 10, 3, 9]]
theorem j4_44555_k9s_dec : IsDecomp (edges .s8 4) j4_44555_k9s := isDecomp_strip (by decide +kernel)
theorem j4_44555_k9s_side : StarM .s8 4 9 (j4_44555_k9s.headD []) := by decide +kernel

/-- V Table 18: `J4 → 3, 54, 9∗`. -/
def j4_35555_k9s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 11, 7], [0, 5, 8, 1, 7], [1, 6, 8, 2, 9], [7, 2, 10, 9, 8], [7, 10, 8, 3, 9], [3, 10, 11]]
theorem j4_35555_k9s_dec : IsDecomp (edges .s8 4) j4_35555_k9s := isDecomp_strip (by decide +kernel)
theorem j4_35555_k9s_side : StarM .s8 4 9 (j4_35555_k9s.headD []) := by decide +kernel

/-- V Table 18: `J4 → 3, 45, 9∗`. -/
def j4_344444_k9s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 11, 7], [0, 5, 8, 7], [1, 7, 2, 9], [1, 6, 8], [8, 2, 10, 9], [3, 8, 10, 11], [7, 10, 3, 9]]
theorem j4_344444_k9s_dec : IsDecomp (edges .s8 4) j4_344444_k9s := isDecomp_strip (by decide +kernel)
theorem j4_344444_k9s_side : StarM .s8 4 9 (j4_344444_k9s.headD []) := by decide +kernel

/-- V Table 18: `J4 → 35, 42, 9∗`. -/
def j4_3333344_k9s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 11, 7], [0, 5, 8, 7], [1, 7, 2, 9], [1, 6, 8], [2, 8, 10], [3, 10, 11], [8, 3, 9], [7, 10, 9]]
theorem j4_3333344_k9s_dec : IsDecomp (edges .s8 4) j4_3333344_k9s := isDecomp_strip (by decide +kernel)
theorem j4_3333344_k9s_side : StarM .s8 4 9 (j4_3333344_k9s.headD []) := by decide +kernel

/-- V Table 18: `J4 → 36, 5, 9∗`. -/
def j4_3333335_k9s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 11, 7], [0, 5, 8, 2, 7], [1, 6, 8], [1, 7, 9], [2, 9, 10], [3, 10, 11], [7, 10, 8], [8, 3, 9]]
theorem j4_3333335_k9s_dec : IsDecomp (edges .s8 4) j4_3333335_k9s := isDecomp_strip (by decide +kernel)
theorem j4_3333335_k9s_side : StarM .s8 4 9 (j4_3333335_k9s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 39, 4, 9∗`. -/
def j5_3333333334_k9s : List (List ℕ) := [[5, 13, 9, 6, 10, 7, 11, 12, 8], [0, 5, 7], [1, 6, 8, 9], [2, 8, 10], [10, 4, 11], [9, 3, 10], [4, 9, 12], [5, 11, 9], [7, 1, 8], [2, 7, 9], [3, 8, 11]]
theorem j5_3333333334_k9s_dec : IsDecomp (edges .s8 5) j5_3333333334_k9s := isDecomp_strip (by decide +kernel)
theorem j5_3333333334_k9s_side : StarM .s8 5 9 (j5_3333333334_k9s.headD []) := by decide +kernel

/-- V Table 18: `J6 → 313, 9∗`. -/
def j6_3333333333333_k9s : List (List ℕ) := [[6, 14, 10, 7, 11, 8, 12, 13, 9], [0, 5, 7], [1, 6, 8], [3, 9, 11], [11, 5, 12], [10, 4, 11], [5, 10, 13], [7, 2, 8], [1, 7, 9], [3, 8, 10], [5, 9, 8], [6, 12, 10], [2, 9, 10], [4, 9, 12]]
theorem j6_3333333333333_k9s_dec : IsDecomp (edges .s8 6) j6_3333333333333_k9s := isDecomp_strip (by decide +kernel)
theorem j6_3333333333333_k9s_side : StarM .s8 6 9 (j6_3333333333333_k9s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 511, 9∗`. -/
def j8_55555555555_k9s : List (List ℕ) := [[8, 16, 12, 11, 15, 14, 10, 13, 9], [0, 5, 11, 8, 7], [5, 9, 1, 6, 8], [1, 8, 2, 9, 7], [7, 11, 3, 8, 10], [5, 12, 10, 2, 7], [9, 12, 13, 5, 10], [3, 10, 11, 4, 9], [6, 14, 12, 4, 10], [6, 13, 14, 11, 9], [8, 14, 7, 15, 12], [6, 11, 13, 7, 12]]
theorem j8_55555555555_k9s_dec : IsDecomp (edges .s8 8) j8_55555555555_k9s := isDecomp_strip (by decide +kernel)
theorem j8_55555555555_k9s_side : StarM .s8 8 9 (j8_55555555555_k9s.headD []) := by decide +kernel

/-- V Table 18: `J9 → 321, 9∗`. -/
def j9_333333333333333333333_k9s : List (List ℕ) := [[9, 17, 13, 12, 16, 15, 11, 14, 10], [0, 5, 7], [1, 6, 9], [7, 1, 8], [8, 13, 16], [7, 15, 9], [8, 2, 9], [3, 8, 10], [5, 13, 9], [4, 9, 12], [3, 9, 11], [2, 7, 10], [6, 13, 10], [10, 4, 11], [5, 10, 12], [5, 11, 8], [13, 15, 14], [8, 15, 12], [6, 14, 8], [7, 13, 11], [11, 6, 12], [7, 12, 14]]
theorem j9_333333333333333333333_k9s_dec : IsDecomp (edges .s8 9) j9_333333333333333333333_k9s := isDecomp_strip (by decide +kernel)
theorem j9_333333333333333333333_k9s_side : StarM .s8 9 9 (j9_333333333333333333333_k9s.headD []) := by decide +kernel

/-- V Table 18: `J4 → 43, 52, 10∗`. -/
def j4_44455_k10s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 3, 11, 7], [0, 5, 8, 1, 7], [1, 6, 8, 2, 9], [2, 7, 9, 10], [7, 10, 11, 8], [8, 10, 3, 9]]
theorem j4_44455_k10s_dec : IsDecomp (edges .s8 4) j4_44455_k10s := isDecomp_strip (by decide +kernel)
theorem j4_44455_k10s_side : StarM .s8 4 10 (j4_44455_k10s.headD []) := by decide +kernel

/-- V Table 18: `J4 → 32, 44, 10∗`. -/
def j4_334444_k10s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 3, 11, 7], [0, 5, 8, 7], [1, 7, 2, 9], [1, 6, 8], [8, 2, 10, 9], [7, 10, 3, 9], [8, 11, 10]]
theorem j4_334444_k10s_dec : IsDecomp (edges .s8 4) j4_334444_k10s := isDecomp_strip (by decide +kernel)
theorem j4_334444_k10s_side : StarM .s8 4 10 (j4_334444_k10s.headD []) := by decide +kernel

/-- V Table 18: `J4 → 34, 52, 10∗`. -/
def j4_333355_k10s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 3, 11, 7], [0, 5, 8, 1, 7], [1, 6, 8, 2, 9], [2, 7, 10], [7, 9, 8], [9, 3, 10], [8, 11, 10]]
theorem j4_333355_k10s_dec : IsDecomp (edges .s8 4) j4_333355_k10s := isDecomp_strip (by decide +kernel)
theorem j4_333355_k10s_side : StarM .s8 4 10 (j4_333355_k10s.headD []) := by decide +kernel

/-- V Table 18: `J4 → 36, 4, 10∗`. -/
def j4_3333334_k10s : List (List ℕ) := [[5, 9, 6, 10, 4, 12, 8, 3, 11, 7], [0, 5, 8, 7], [1, 7, 9], [1, 6, 8], [2, 7, 10], [9, 3, 10], [8, 2, 9], [8, 11, 10]]
theorem j4_3333334_k10s_dec : IsDecomp (edges .s8 4) j4_3333334_k10s := isDecomp_strip (by decide +kernel)
theorem j4_3333334_k10s_side : StarM .s8 4 10 (j4_3333334_k10s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 56, 10∗`. -/
def j5_555555_k10s : List (List ℕ) := [[5, 13, 9, 6, 10, 7, 11, 4, 12, 8], [0, 5, 9, 8, 7], [1, 8, 10, 2, 9], [1, 6, 8, 2, 7], [3, 9, 4, 10, 11], [9, 11, 8, 3, 10], [5, 11, 12, 9, 7]]
theorem j5_555555_k10s_dec : IsDecomp (edges .s8 5) j5_555555_k10s := isDecomp_strip (by decide +kernel)
theorem j5_555555_k10s_side : StarM .s8 5 10 (j5_555555_k10s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 310, 10∗`. -/
def j5_3333333333_k10s : List (List ℕ) := [[6, 10, 7, 11, 5, 13, 9, 4, 12, 8], [0, 5, 7], [1, 6, 9], [7, 1, 8], [5, 9, 8], [2, 8, 10], [10, 4, 11], [2, 7, 9], [9, 3, 10], [9, 12, 11], [3, 8, 11]]
theorem j5_3333333333_k10s_dec : IsDecomp (edges .s8 5) j5_3333333333_k10s := isDecomp_strip (by decide +kernel)
theorem j5_3333333333_k10s_side : StarM .s8 5 10 (j5_3333333333_k10s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 4, 55, 11∗`. -/
def j5_455555_k11s : List (List ℕ) := [[5, 13, 9, 6, 10, 3, 8, 12, 4, 11, 7], [0, 5, 9, 8, 7], [1, 6, 8, 2, 9], [5, 11, 9, 10, 8], [2, 7, 9, 4, 10], [3, 9, 12, 11], [1, 8, 11, 10, 7]]
theorem j5_455555_k11s_dec : IsDecomp (edges .s8 5) j5_455555_k11s := isDecomp_strip (by decide +kernel)
theorem j5_455555_k11s_side : StarM .s8 5 11 (j5_455555_k11s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 46, 5, 11∗`. -/
def j5_4444445_k11s : List (List ℕ) := [[5, 13, 9, 6, 10, 3, 8, 12, 4, 11, 7], [0, 5, 11, 8, 7], [1, 6, 8, 9], [2, 9, 11, 10], [3, 9, 12, 11], [7, 10, 4, 9], [1, 8, 2, 7], [5, 9, 10, 8]]
theorem j5_4444445_k11s_dec : IsDecomp (edges .s8 5) j5_4444445_k11s := isDecomp_strip (by decide +kernel)
theorem j5_4444445_k11s_side : StarM .s8 5 11 (j5_4444445_k11s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 33, 54, 11∗`. -/
def j5_3335555_k11s : List (List ℕ) := [[5, 13, 9, 6, 10, 3, 8, 12, 4, 11, 7], [0, 5, 9, 8, 7], [1, 7, 10, 2, 9], [1, 6, 8], [2, 7, 9, 10, 8], [3, 9, 4, 10, 11], [5, 11, 8], [9, 12, 11]]
theorem j5_3335555_k11s_dec : IsDecomp (edges .s8 5) j5_3335555_k11s := isDecomp_strip (by decide +kernel)
theorem j5_3335555_k11s_side : StarM .s8 5 11 (j5_3335555_k11s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 33, 45, 11∗`. -/
def j5_33344444_k11s : List (List ℕ) := [[5, 13, 9, 6, 10, 3, 8, 12, 4, 11, 7], [0, 5, 8, 7], [1, 7, 2, 9], [1, 6, 8], [8, 2, 10, 9], [3, 9, 11], [5, 11, 12, 9], [7, 10, 4, 9], [8, 11, 10]]
theorem j5_33344444_k11s_dec : IsDecomp (edges .s8 5) j5_33344444_k11s := isDecomp_strip (by decide +kernel)
theorem j5_33344444_k11s_side : StarM .s8 5 11 (j5_33344444_k11s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 37, 42, 11∗`. -/
def j5_333333344_k11s : List (List ℕ) := [[5, 13, 9, 6, 10, 3, 8, 12, 4, 11, 7], [0, 5, 8, 7], [1, 7, 9], [1, 6, 8], [5, 11, 12, 9], [9, 4, 10], [3, 9, 11], [8, 2, 9], [2, 7, 10], [8, 11, 10]]
theorem j5_333333344_k11s_dec : IsDecomp (edges .s8 5) j5_333333344_k11s := isDecomp_strip (by decide +kernel)
theorem j5_333333344_k11s_side : StarM .s8 5 11 (j5_333333344_k11s.headD []) := by decide +kernel

/-- V Table 18: `J5 → 38, 5, 11∗`. -/
def j5_333333335_k11s : List (List ℕ) := [[5, 13, 9, 3, 10, 6, 8, 12, 4, 11, 7], [7, 1, 8], [1, 6, 9], [0, 5, 11, 10, 7], [9, 4, 10], [2, 8, 10], [5, 9, 8], [3, 8, 11], [2, 7, 9], [9, 12, 11]]
theorem j5_333333335_k11s_dec : IsDecomp (edges .s8 5) j5_333333335_k11s := isDecomp_strip (by decide +kernel)
theorem j5_333333335_k11s_side : StarM .s8 5 11 (j5_333333335_k11s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 59, 11∗`. -/
def j7_555555555_k11s : List (List ℕ) := [[5, 13, 9, 12, 8, 6, 14, 10, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 9, 2, 8], [6, 11, 12, 4, 10], [5, 11, 7, 10, 8], [3, 8, 11, 4, 9], [5, 10, 13, 6, 12], [7, 13, 14, 11, 9], [3, 10, 12, 13, 11]]
theorem j7_555555555_k11s_dec : IsDecomp (edges .s8 7) j7_555555555_k11s := isDecomp_strip (by decide +kernel)
theorem j7_555555555_k11s_side : StarM .s8 7 11 (j7_555555555_k11s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 315, 11∗`. -/
def j7_333333333333333_k11s : List (List ℕ) := [[5, 11, 15, 7, 13, 9, 6, 14, 10, 12, 8], [5, 10, 9], [0, 5, 7], [3, 9, 11], [11, 6, 12], [5, 12, 13], [4, 9, 12], [1, 7, 9], [8, 2, 9], [1, 6, 8], [3, 8, 10], [2, 7, 10], [10, 4, 11], [6, 13, 10], [7, 11, 8], [11, 14, 13]]
theorem j7_333333333333333_k11s_dec : IsDecomp (edges .s8 7) j7_333333333333333_k11s := isDecomp_strip (by decide +kernel)
theorem j7_333333333333333_k11s_side : StarM .s8 7 11 (j7_333333333333333_k11s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 4, 58, 12∗`. -/
def j7_455555555_k12s : List (List ℕ) := [[5, 13, 9, 4, 12, 8, 6, 14, 10, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 9, 2, 8], [5, 11, 9, 3, 8], [6, 12, 9, 7, 10], [8, 11, 12, 5, 10], [4, 11, 6, 13, 10], [7, 13, 14, 11], [3, 10, 12, 13, 11]]
theorem j7_455555555_k12s_dec : IsDecomp (edges .s8 7) j7_455555555_k12s := isDecomp_strip (by decide +kernel)
theorem j7_455555555_k12s_side : StarM .s8 7 12 (j7_455555555_k12s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 46, 54, 12∗`. -/
def j7_4444445555_k12s : List (List ℕ) := [[5, 13, 9, 4, 12, 8, 6, 14, 10, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 9, 2, 8], [5, 11, 9, 3, 8], [6, 11, 3, 10], [7, 10, 12, 9], [8, 11, 4, 10], [5, 10, 13, 12], [11, 13, 6, 12], [7, 13, 14, 11]]
theorem j7_4444445555_k12s_dec : IsDecomp (edges .s8 7) j7_4444445555_k12s := isDecomp_strip (by decide +kernel)
theorem j7_4444445555_k12s_side : StarM .s8 7 12 (j7_4444445555_k12s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 411, 12∗`. -/
def j7_44444444444_k12s : List (List ℕ) := [[5, 13, 9, 4, 12, 8, 6, 14, 10, 11, 15, 7], [0, 5, 8, 7], [1, 7, 2, 9], [1, 6, 9, 8], [2, 8, 3, 10], [5, 11, 7, 9], [3, 9, 12, 11], [6, 12, 5, 10], [7, 13, 12, 10], [9, 11, 8, 10], [4, 11, 13, 10], [6, 11, 14, 13]]
theorem j7_44444444444_k12s_dec : IsDecomp (edges .s8 7) j7_44444444444_k12s := isDecomp_strip (by decide +kernel)
theorem j7_44444444444_k12s_side : StarM .s8 7 12 (j7_44444444444_k12s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 33, 57, 12∗`. -/
def j7_3335555555_k12s : List (List ℕ) := [[5, 13, 9, 4, 12, 8, 6, 14, 10, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 9, 2, 8], [5, 11, 3, 10, 8], [5, 10, 12], [6, 11, 9, 7, 10], [3, 8, 11, 12, 9], [7, 13, 10, 4, 11], [12, 6, 13], [11, 14, 13]]
theorem j7_3335555555_k12s_dec : IsDecomp (edges .s8 7) j7_3335555555_k12s := isDecomp_strip (by decide +kernel)
theorem j7_3335555555_k12s_side : StarM .s8 7 12 (j7_3335555555_k12s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 33, 45, 53, 12∗`. -/
def j7_33344444555_k12s : List (List ℕ) := [[5, 13, 9, 4, 12, 8, 6, 14, 10, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 9, 2, 8], [5, 11, 3, 8], [6, 13, 7, 10], [3, 10, 12, 9], [7, 11, 9], [8, 11, 4, 10], [5, 10, 13, 12], [11, 6, 12], [11, 14, 13]]
theorem j7_33344444555_k12s_dec : IsDecomp (edges .s8 7) j7_33344444555_k12s := isDecomp_strip (by decide +kernel)
theorem j7_33344444555_k12s_side : StarM .s8 7 12 (j7_33344444555_k12s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 38, 45, 12∗`. -/
def j7_3333333344444_k12s : List (List ℕ) := [[5, 13, 9, 4, 12, 8, 6, 14, 10, 11, 15, 7], [0, 5, 8, 7], [1, 7, 2, 9], [1, 6, 9, 8], [2, 8, 10], [6, 11, 4, 10], [7, 11, 9], [3, 8, 11], [3, 10, 12, 9], [5, 10, 9], [7, 13, 10], [11, 5, 12], [12, 6, 13], [11, 14, 13]]
theorem j7_3333333344444_k12s_dec : IsDecomp (edges .s8 7) j7_3333333344444_k12s := isDecomp_strip (by decide +kernel)
theorem j7_3333333344444_k12s_side : StarM .s8 7 12 (j7_3333333344444_k12s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 312, 42, 12∗`. -/
def j7_33333333333344_k12s : List (List ℕ) := [[5, 13, 9, 4, 12, 8, 6, 14, 10, 11, 15, 7], [0, 5, 11, 7], [7, 1, 8], [6, 11, 4, 10], [9, 3, 10], [1, 6, 9], [2, 8, 10], [2, 7, 9], [3, 8, 11], [5, 9, 8], [5, 10, 12], [9, 12, 11], [12, 6, 13], [7, 13, 10], [11, 14, 13]]
theorem j7_33333333333344_k12s_dec : IsDecomp (edges .s8 7) j7_33333333333344_k12s := isDecomp_strip (by decide +kernel)
theorem j7_33333333333344_k12s_side : StarM .s8 7 12 (j7_33333333333344_k12s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 313, 5, 12∗`. -/
def j7_33333333333335_k12s : List (List ℕ) := [[5, 8, 12, 6, 9, 13, 14, 10, 4, 11, 15, 7], [0, 5, 12, 13, 7], [6, 13, 10], [5, 11, 13], [1, 7, 9], [1, 6, 8], [5, 10, 9], [8, 2, 9], [2, 7, 10], [6, 11, 14], [7, 11, 8], [3, 8, 10], [3, 9, 11], [10, 12, 11], [4, 9, 12]]
theorem j7_33333333333335_k12s_dec : IsDecomp (edges .s8 7) j7_33333333333335_k12s := isDecomp_strip (by decide +kernel)
theorem j7_33333333333335_k12s_side : StarM .s8 7 12 (j7_33333333333335_k12s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 316, 4, 12∗`. -/
def j8_33333333333333334_k12s : List (List ℕ) := [[5, 9, 13, 6, 10, 14, 8, 16, 12, 11, 15, 7], [5, 10, 8], [0, 5, 12, 7], [3, 8, 11], [7, 1, 8], [1, 6, 9], [8, 2, 9], [4, 9, 12], [2, 7, 10], [9, 3, 10], [10, 4, 11], [7, 11, 9], [5, 11, 13], [6, 12, 8], [10, 13, 12], [13, 7, 14], [6, 11, 14], [12, 15, 14]]
theorem j8_33333333333333334_k12s_dec : IsDecomp (edges .s8 8) j8_33333333333333334_k12s := isDecomp_strip (by decide +kernel)
theorem j8_33333333333333334_k12s_side : StarM .s8 8 12 (j8_33333333333333334_k12s.headD []) := by decide +kernel

/-- V Table 18: `J9 → 512, 12∗`. -/
def j9_555555555555_k12s : List (List ℕ) := [[7, 10, 14, 6, 11, 15, 9, 17, 13, 12, 16, 8], [0, 5, 8, 1, 7], [1, 6, 8, 2, 9], [5, 9, 10, 2, 7], [8, 3, 10, 6, 9], [7, 13, 11, 3, 9], [8, 12, 4, 9, 11], [7, 15, 12, 10, 11], [4, 11, 12, 5, 10], [5, 11, 14, 8, 13], [8, 15, 16, 13, 10], [9, 13, 14, 7, 12], [6, 13, 15, 14, 12]]
theorem j9_555555555555_k12s_dec : IsDecomp (edges .s8 9) j9_555555555555_k12s := isDecomp_strip (by decide +kernel)
theorem j9_555555555555_k12s_side : StarM .s8 9 12 (j9_555555555555_k12s.headD []) := by decide +kernel

/-- V Table 18: `J9 → 320, 12∗`. -/
def j9_33333333333333333333_k12s : List (List ℕ) := [[7, 15, 11, 14, 10, 6, 9, 17, 13, 12, 16, 8], [9, 3, 10], [0, 5, 7], [6, 11, 13], [1, 6, 8], [7, 12, 11], [4, 9, 11], [3, 8, 11], [10, 5, 11], [1, 7, 9], [8, 2, 9], [2, 7, 10], [5, 12, 8], [4, 10, 12], [8, 13, 10], [5, 13, 9], [6, 12, 14], [13, 7, 14], [14, 8, 15], [9, 15, 12], [13, 16, 15]]
theorem j9_33333333333333333333_k12s_dec : IsDecomp (edges .s8 9) j9_33333333333333333333_k12s := isDecomp_strip (by decide +kernel)
theorem j9_33333333333333333333_k12s_side : StarM .s8 9 12 (j9_33333333333333333333_k12s.headD []) := by decide +kernel

/-- V Table 18: `J12 → 328, 12∗`. -/
def j12_3333333333333333333333333333_k12s : List (List ℕ) := [[10, 12, 20, 16, 13, 17, 9, 14, 18, 19, 15, 11], [0, 5, 7], [1, 6, 9], [7, 1, 8], [2, 7, 10], [8, 2, 9], [3, 8, 10], [3, 9, 11], [9, 4, 10], [4, 11, 12], [6, 11, 13], [5, 12, 9], [5, 11, 8], [5, 10, 13], [6, 12, 8], [6, 14, 10], [12, 18, 16], [7, 14, 11], [7, 13, 9], [8, 13, 15], [7, 12, 15], [12, 14, 13], [10, 15, 18], [17, 11, 18], [14, 17, 15], [16, 10, 17], [8, 14, 16], [15, 9, 16], [11, 16, 19]]
theorem j12_3333333333333333333333333333_k12s_dec : IsDecomp (edges .s8 12) j12_3333333333333333333333333333_k12s := isDecomp_strip (by decide +kernel)
theorem j12_3333333333333333333333333333_k12s_side : StarM .s8 12 12 (j12_3333333333333333333333333333_k12s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 42, 57, 13∗`. -/
def j7_445555555_k13s : List (List ℕ) := [[5, 8, 12, 4, 10, 14, 6, 13, 9, 3, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 9, 2, 8], [10, 12, 13, 5, 11], [6, 10, 3, 8], [7, 13, 11, 4, 9], [7, 11, 12, 5, 10], [9, 12, 6, 11], [8, 11, 14, 13, 10]]
theorem j7_445555555_k13s_dec : IsDecomp (edges .s8 7) j7_445555555_k13s := isDecomp_strip (by decide +kernel)
theorem j7_445555555_k13s_side : StarM .s8 7 13 (j7_445555555_k13s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 47, 53, 13∗`. -/
def j7_4444444555_k13s : List (List ℕ) := [[5, 8, 12, 4, 10, 14, 6, 13, 9, 3, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 9, 2, 8], [5, 10, 12, 13], [6, 10, 3, 8], [4, 9, 12, 11], [5, 12, 6, 11], [7, 13, 11, 9], [7, 11, 8, 10], [10, 13, 14, 11]]
theorem j7_4444444555_k13s_dec : IsDecomp (edges .s8 7) j7_4444444555_k13s := isDecomp_strip (by decide +kernel)
theorem j7_4444444555_k13s_side : StarM .s8 7 13 (j7_4444444555_k13s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 3, 58, 13∗`. -/
def j7_355555555_k13s : List (List ℕ) := [[5, 8, 12, 4, 10, 14, 6, 13, 9, 3, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 8], [6, 10, 8, 2, 9], [7, 11, 8, 3, 10], [10, 12, 13, 5, 11], [4, 9, 12, 6, 11], [11, 13, 10, 5, 12], [7, 13, 14, 11, 9]]
theorem j7_355555555_k13s_dec : IsDecomp (edges .s8 7) j7_355555555_k13s := isDecomp_strip (by decide +kernel)
theorem j7_355555555_k13s_side : StarM .s8 7 13 (j7_355555555_k13s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 3, 410, 13∗`. -/
def j7_34444444444_k13s : List (List ℕ) := [[5, 8, 12, 4, 10, 14, 6, 13, 9, 3, 11, 15, 7], [0, 5, 9, 7], [7, 1, 9, 8], [1, 6, 8], [2, 8, 3, 10], [2, 7, 10, 9], [11, 5, 13, 12], [6, 11, 4, 9], [6, 12, 5, 10], [7, 13, 14, 11], [8, 11, 13, 10], [10, 12, 9, 11]]
theorem j7_34444444444_k13s_dec : IsDecomp (edges .s8 7) j7_34444444444_k13s := isDecomp_strip (by decide +kernel)
theorem j7_34444444444_k13s_side : StarM .s8 7 13 (j7_34444444444_k13s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 36, 55, 13∗`. -/
def j7_33333355555_k13s : List (List ℕ) := [[5, 8, 12, 4, 10, 14, 6, 13, 9, 3, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 2, 10, 9], [1, 6, 8], [6, 10, 8, 2, 9], [7, 11, 8, 3, 10], [5, 12, 13], [7, 13, 10, 12, 9], [4, 9, 11], [10, 5, 11], [11, 6, 12], [11, 14, 13]]
theorem j7_33333355555_k13s_dec : IsDecomp (edges .s8 7) j7_33333355555_k13s := isDecomp_strip (by decide +kernel)
theorem j7_33333355555_k13s_side : StarM .s8 7 13 (j7_33333355555_k13s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 311, 52, 13∗`. -/
def j7_3333333333355_k13s : List (List ℕ) := [[5, 8, 12, 4, 10, 14, 6, 13, 9, 3, 11, 15, 7], [0, 5, 11, 8, 7], [8, 2, 9], [1, 6, 8], [1, 7, 9], [2, 7, 11, 12, 10], [3, 8, 10], [5, 10, 9], [4, 9, 11], [6, 12, 9], [6, 11, 10], [5, 12, 13], [7, 13, 10], [11, 14, 13]]
theorem j7_3333333333355_k13s_dec : IsDecomp (edges .s8 7) j7_3333333333355_k13s := isDecomp_strip (by decide +kernel)
theorem j7_3333333333355_k13s_side : StarM .s8 7 13 (j7_3333333333355_k13s.headD []) := by decide +kernel

/-- V Table 18: `J7 → 313, 4, 13∗`. -/
def j7_33333333333334_k13s : List (List ℕ) := [[5, 8, 12, 4, 10, 14, 6, 13, 9, 3, 11, 15, 7], [0, 5, 13, 7], [1, 6, 8], [1, 7, 9], [2, 7, 10], [7, 11, 8], [8, 2, 9], [3, 8, 10], [4, 9, 11], [6, 12, 9], [5, 10, 9], [6, 11, 10], [11, 5, 12], [10, 13, 12], [11, 14, 13]]
theorem j7_33333333333334_k13s_dec : IsDecomp (edges .s8 7) j7_33333333333334_k13s := isDecomp_strip (by decide +kernel)
theorem j7_33333333333334_k13s_side : StarM .s8 7 13 (j7_33333333333334_k13s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 317, 13∗`. -/
def j8_33333333333333333_k13s : List (List ℕ) := [[5, 11, 15, 7, 13, 9, 6, 14, 10, 4, 12, 16, 8], [0, 5, 7], [5, 12, 9], [1, 7, 9], [8, 2, 9], [4, 9, 11], [9, 3, 10], [1, 6, 8], [2, 7, 10], [5, 10, 13], [6, 11, 10], [8, 12, 10], [3, 8, 11], [12, 6, 13], [11, 14, 13], [7, 12, 11], [7, 14, 8], [12, 15, 14]]
theorem j8_33333333333333333_k13s_dec : IsDecomp (edges .s8 8) j8_33333333333333333_k13s := isDecomp_strip (by decide +kernel)
theorem j8_33333333333333333_k13s_side : StarM .s8 8 13 (j8_33333333333333333_k13s.headD []) := by decide +kernel

/-- V Table 18: `J9 → 4, 511, 13∗`. -/
def j9_455555555555_k13s : List (List ℕ) := [[5, 13, 17, 9, 12, 16, 15, 11, 14, 10, 6, 8, 7], [0, 5, 8, 1, 7], [1, 6, 14, 8, 9], [2, 8, 3, 9, 10], [5, 10, 7, 2, 9], [3, 10, 8, 12, 11], [10, 4, 12, 5, 11], [6, 12, 13, 7, 9], [8, 13, 9, 4, 11], [7, 12, 10, 13, 11], [13, 16, 8, 15, 14], [9, 15, 13, 6, 11], [7, 14, 12, 15]]
theorem j9_455555555555_k13s_dec : IsDecomp (edges .s8 9) j9_455555555555_k13s := isDecomp_strip (by decide +kernel)
theorem j9_455555555555_k13s_side : StarM .s8 9 13 (j9_455555555555_k13s.headD []) := by decide +kernel

/-- V Table 18: `J11 → 515, 13∗`. -/
def j11_555555555555555_k13s : List (List ℕ) := [[7, 15, 19, 11, 14, 18, 17, 13, 16, 12, 10, 9, 8], [0, 5, 8, 1, 7], [1, 6, 8, 2, 9], [7, 11, 3, 8, 10], [5, 13, 10, 2, 7], [5, 11, 10, 6, 9], [3, 10, 4, 11, 9], [8, 14, 10, 5, 12], [4, 9, 13, 11, 12], [6, 12, 7, 13, 14], [7, 14, 12, 15, 9], [8, 15, 13, 6, 11], [9, 16, 8, 13, 12], [14, 9, 17, 16, 15], [11, 17, 10, 18, 15], [14, 17, 15, 10, 16]]
theorem j11_555555555555555_k13s_dec : IsDecomp (edges .s8 11) j11_555555555555555_k13s := isDecomp_strip (by decide +kernel)
theorem j11_555555555555555_k13s_side : StarM .s8 11 13 (j11_555555555555555_k13s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 510, 14∗`. -/
def j8_5555555555_k14s : List (List ℕ) := [[5, 13, 9, 6, 14, 10, 4, 12, 16, 8, 3, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 10, 2, 9], [5, 10, 6, 1, 8], [2, 7, 9, 10, 8], [3, 10, 11, 4, 9], [6, 12, 9, 11, 8], [7, 14, 8, 12, 11], [13, 7, 12, 15, 14], [5, 12, 10, 13, 11], [12, 14, 11, 6, 13]]
theorem j8_5555555555_k14s_dec : IsDecomp (edges .s8 8) j8_5555555555_k14s := isDecomp_strip (by decide +kernel)
theorem j8_5555555555_k14s_side : StarM .s8 8 14 (j8_5555555555_k14s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 45, 56, 14∗`. -/
def j8_44444555555_k14s : List (List ℕ) := [[5, 13, 9, 6, 14, 10, 4, 12, 16, 8, 3, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 10, 2, 9], [5, 10, 6, 1, 8], [2, 7, 9, 10, 8], [3, 10, 11, 4, 9], [6, 12, 9, 11, 8], [7, 14, 12, 11], [6, 11, 14, 13], [8, 14, 15, 12], [10, 13, 7, 12], [5, 12, 13, 11]]
theorem j8_44444555555_k14s_dec : IsDecomp (edges .s8 8) j8_44444555555_k14s := isDecomp_strip (by decide +kernel)
theorem j8_44444555555_k14s_side : StarM .s8 8 14 (j8_44444555555_k14s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 410, 52, 14∗`. -/
def j8_444444444455_k14s : List (List ℕ) := [[5, 13, 9, 6, 14, 10, 4, 12, 16, 8, 3, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 10, 2, 9], [1, 6, 10, 8], [2, 7, 11, 8], [5, 11, 6, 8], [7, 12, 10, 9], [4, 9, 12, 11], [5, 10, 13, 12], [6, 13, 14, 12], [8, 14, 15, 12], [3, 10, 11, 9], [11, 14, 7, 13]]
theorem j8_444444444455_k14s_dec : IsDecomp (edges .s8 8) j8_444444444455_k14s := isDecomp_strip (by decide +kernel)
theorem j8_444444444455_k14s_side : StarM .s8 8 14 (j8_444444444455_k14s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 32, 411, 14∗`. -/
def j8_3344444444444_k14s : List (List ℕ) := [[5, 13, 9, 6, 14, 10, 4, 12, 16, 8, 3, 11, 15, 7], [0, 5, 8, 7], [1, 7, 2, 9], [1, 6, 8], [5, 11, 8, 9], [2, 8, 10], [6, 12, 9, 10], [7, 11, 4, 9], [8, 14, 15, 12], [3, 10, 11, 9], [11, 14, 7, 13], [11, 6, 13, 12], [7, 12, 5, 10], [10, 13, 14, 12]]
theorem j8_3344444444444_k14s_dec : IsDecomp (edges .s8 8) j8_3344444444444_k14s := isDecomp_strip (by decide +kernel)
theorem j8_3344444444444_k14s_side : StarM .s8 8 14 (j8_3344444444444_k14s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 36, 43, 54, 14∗`. -/
def j8_3333334445555_k14s : List (List ℕ) := [[5, 13, 9, 6, 14, 10, 4, 12, 16, 8, 3, 11, 15, 7], [0, 5, 9, 8, 7], [1, 7, 10, 2, 9], [1, 6, 8], [2, 7, 9, 10, 8], [3, 10, 11, 4, 9], [5, 11, 8], [5, 10, 12], [6, 11, 13, 10], [7, 12, 9, 11], [12, 6, 13], [13, 7, 14], [8, 14, 15, 12], [11, 14, 12]]
theorem j8_3333334445555_k14s_dec : IsDecomp (edges .s8 8) j8_3333334445555_k14s := isDecomp_strip (by decide +kernel)
theorem j8_3333334445555_k14s_side : StarM .s8 8 14 (j8_3333334445555_k14s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 314, 42, 14∗`. -/
def j8_3333333333333344_k14s : List (List ℕ) := [[5, 13, 9, 6, 14, 10, 4, 12, 16, 8, 3, 11, 15, 7], [0, 5, 8, 7], [1, 7, 9], [8, 2, 9], [1, 6, 12, 8], [2, 7, 10], [6, 10, 8], [9, 3, 10], [4, 9, 11], [10, 5, 11], [5, 12, 9], [10, 13, 12], [7, 12, 11], [6, 11, 13], [8, 14, 11], [13, 7, 14], [12, 15, 14]]
theorem j8_3333333333333344_k14s_dec : IsDecomp (edges .s8 8) j8_3333333333333344_k14s := isDecomp_strip (by decide +kernel)
theorem j8_3333333333333344_k14s_side : StarM .s8 8 14 (j8_3333333333333344_k14s.headD []) := by decide +kernel

/-- V Table 18: `J8 → 315, 5, 14∗`. -/
def j8_3333333333333335_k14s : List (List ℕ) := [[5, 13, 9, 6, 14, 10, 4, 12, 16, 8, 3, 11, 15, 7], [0, 5, 9, 1, 7], [9, 3, 10], [1, 6, 8], [2, 7, 9], [4, 9, 11], [2, 8, 10], [6, 13, 10], [11, 6, 12], [8, 12, 9], [5, 10, 12], [5, 11, 8], [7, 11, 10], [11, 14, 13], [12, 7, 13], [7, 14, 8], [12, 15, 14]]
theorem j8_3333333333333335_k14s_dec : IsDecomp (edges .s8 8) j8_3333333333333335_k14s := isDecomp_strip (by decide +kernel)
theorem j8_3333333333333335_k14s_side : StarM .s8 8 14 (j8_3333333333333335_k14s.headD []) := by decide +kernel

/-- V Table 18: `J9 → 318, 4, 14∗`. -/
def j9_3333333333333333334_k14s : List (List ℕ) := [[5, 13, 17, 9, 4, 10, 14, 6, 12, 16, 15, 11, 8, 7], [0, 5, 11, 7], [1, 7, 9], [1, 6, 8], [5, 12, 8], [8, 13, 16], [3, 9, 11], [2, 7, 10], [8, 2, 9], [3, 8, 10], [5, 10, 9], [6, 11, 10], [6, 13, 9], [4, 11, 12], [10, 13, 12], [9, 15, 12], [11, 14, 13], [7, 13, 15], [7, 12, 14], [14, 8, 15]]
theorem j9_3333333333333333334_k14s_dec : IsDecomp (edges .s8 9) j9_3333333333333333334_k14s := isDecomp_strip (by decide +kernel)
theorem j9_3333333333333333334_k14s_side : StarM .s8 9 14 (j9_3333333333333333334_k14s.headD []) := by decide +kernel

/-- V Table 18: `J10 → 322, 14∗`. -/
def j10_3333333333333333333333_k14s : List (List ℕ) := [[5, 12, 16, 17, 13, 9, 15, 11, 7, 10, 18, 14, 6, 8], [0, 5, 7], [7, 1, 8], [1, 6, 9], [2, 7, 9], [2, 8, 10], [10, 16, 14], [5, 10, 13], [6, 12, 10], [10, 4, 11], [9, 3, 10], [3, 8, 11], [5, 11, 9], [4, 9, 12], [6, 11, 13], [8, 13, 12], [9, 14, 17], [8, 16, 9], [11, 14, 12], [13, 7, 14], [7, 12, 15], [14, 8, 15], [13, 16, 15]]
theorem j10_3333333333333333333333_k14s_dec : IsDecomp (edges .s8 10) j10_3333333333333333333333_k14s := isDecomp_strip (by decide +kernel)
theorem j10_3333333333333333333333_k14s_side : StarM .s8 10 14 (j10_3333333333333333333333_k14s.headD []) := by decide +kernel

/-- Added: `J7 → 5¹⁰, 6 (added, found by computer search)`. -/
def j7_5555555555_k6 : List (List ℕ) := [[8, 9, 11, 13, 14, 10], [6, 10, 11, 12, 13], [5, 12, 9, 7, 13], [1, 6, 11, 8, 7], [3, 8, 5, 9, 10], [2, 7, 10, 13, 9], [2, 8, 6, 12, 10], [4, 10, 5, 7, 11], [1, 8, 12, 4, 9], [0, 5, 11, 15, 7], [3, 9, 6, 14, 11]]
theorem j7_5555555555_k6_dec : IsDecomp (edges .s8 7) j7_5555555555_k6 := isDecomp_strip (by decide +kernel)
theorem j7_5555555555_k6_side : WinIn 6 7 16 (j7_5555555555_k6.headD []) := by decide +kernel

end Alspach.JFW.Sof8
