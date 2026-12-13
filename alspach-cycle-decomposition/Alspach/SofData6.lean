module

public import Alspach.SofGlue

@[expose] public section

/-!
# Strip S6 (`S = {1,2,3,4,5,7}`): the `J_n` entries of V Tables 10-12

Generated from V's tables. Every entry is kernel-checked (`checkCover`); the `k`-cycle
is listed first. Side conditions: `WinIn 6 0 10` (Lemma 65: the 6-cycle lies on `{0, …, 9}`; V says
`{4, …, 9}`), `StarM` (Lemma 66 table).
-/

namespace Alspach.JFW.Sof6

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofGlue

/-- V Table 12: `J1 → 32`. -/
def j1_33 : List (List ℕ) := [[0, 7, 5], [6, 3, 7]]
theorem j1_33_dec : IsDecomp (edges .s6 1) j1_33 := isDecomp_strip (by decide +kernel)
theorem j1_33_len : j1_33.map List.length = [3, 3] := rfl

/-- V Table 12: `J2 → 3, 4, 5`. -/
def j2_345 : List (List ℕ) := [[0, 7, 5], [3, 7, 8, 1, 6], [6, 8, 4, 7]]
theorem j2_345_dec : IsDecomp (edges .s6 2) j2_345 := isDecomp_strip (by decide +kernel)
theorem j2_345_len : j2_345.map List.length = [3, 5, 4] := rfl

/-- V Table 12: `J3 → 42, 52`. -/
def j3_4455 : List (List ℕ) := [[0, 7, 6, 8, 5], [3, 7, 8, 1, 6], [5, 9, 2, 7], [4, 8, 9, 7]]
theorem j3_4455_dec : IsDecomp (edges .s6 3) j3_4455 := isDecomp_strip (by decide +kernel)
theorem j3_4455_len : j3_4455.map List.length = [5, 5, 4, 4] := rfl

/-- V Table 12: `J3 → 3, 53`. -/
def j3_3555 : List (List ℕ) := [[0, 7, 6, 8, 5], [3, 7, 8, 1, 6], [4, 8, 9, 2, 7], [5, 9, 7]]
theorem j3_3555_dec : IsDecomp (edges .s6 3) j3_3555 := isDecomp_strip (by decide +kernel)
theorem j3_3555_len : j3_3555.map List.length = [5, 5, 5, 3] := rfl

/-- V Table 12: `J3 → 32, 43`. -/
def j3_33444 : List (List ℕ) := [[0, 7, 8, 5], [6, 3, 7], [1, 8, 6], [4, 8, 9, 7], [5, 9, 2, 7]]
theorem j3_33444_dec : IsDecomp (edges .s6 3) j3_33444 := isDecomp_strip (by decide +kernel)
theorem j3_33444_len : j3_33444.map List.length = [4, 3, 3, 4, 4] := rfl

/-- V Table 12: `J4 → 4, 54`. -/
def j4_45555 : List (List ℕ) := [[0, 7, 6, 8, 5], [3, 7, 8, 1, 6], [5, 9, 2, 7], [8, 3, 10, 6, 9], [4, 8, 10, 9, 7]]
theorem j4_45555_dec : IsDecomp (edges .s6 4) j4_45555 := isDecomp_strip (by decide +kernel)
theorem j4_45555_len : j4_45555.map List.length = [5, 5, 4, 5, 5] := rfl

/-- V Table 12: `J4 → 46`. -/
def j4_444444 : List (List ℕ) := [[0, 7, 8, 5], [1, 8, 9, 6], [5, 9, 2, 7], [3, 10, 9, 7], [6, 8, 4, 7], [3, 8, 10, 6]]
theorem j4_444444_dec : IsDecomp (edges .s6 4) j4_444444 := isDecomp_strip (by decide +kernel)
theorem j4_444444_len : j4_444444.map List.length = [4, 4, 4, 4, 4, 4] := rfl

/-- V Table 12: `J4 → 3, 44, 5`. -/
def j4_344445 : List (List ℕ) := [[0, 7, 6, 8, 5], [1, 8, 9, 6], [5, 9, 2, 7], [3, 8, 4, 7], [3, 10, 6], [7, 9, 10, 8]]
theorem j4_344445_dec : IsDecomp (edges .s6 4) j4_344445 := isDecomp_strip (by decide +kernel)
theorem j4_344445_len : j4_344445.map List.length = [5, 4, 4, 4, 3, 4] := rfl

/-- V Table 12: `J5 → 56`. -/
def j5_555555 : List (List ℕ) := [[0, 7, 6, 8, 5], [3, 7, 8, 1, 6], [2, 9, 8, 10, 7], [4, 9, 10, 3, 8], [5, 9, 11, 4, 7], [7, 11, 10, 6, 9]]
theorem j5_555555_dec : IsDecomp (edges .s6 5) j5_555555 := isDecomp_strip (by decide +kernel)
theorem j5_555555_len : j5_555555.map List.length = [5, 5, 5, 5, 5, 5] := rfl

/-- V Table 12: `J5 → 45, 52`. -/
def j5_4444455 : List (List ℕ) := [[0, 7, 6, 8, 5], [3, 7, 8, 1, 6], [5, 9, 2, 7], [8, 3, 10, 9], [4, 8, 10, 7], [6, 10, 11, 9], [7, 11, 4, 9]]
theorem j5_4444455_dec : IsDecomp (edges .s6 5) j5_4444455 := isDecomp_strip (by decide +kernel)
theorem j5_4444455_len : j5_4444455.map List.length = [5, 5, 4, 4, 4, 4, 4] := rfl

/-- V Table 12: `J6 → 49`. -/
def j6_444444444 : List (List ℕ) := [[0, 7, 8, 5], [1, 8, 9, 6], [5, 9, 2, 7], [3, 10, 11, 8], [3, 7, 10, 6], [6, 8, 4, 7], [7, 11, 4, 9], [9, 11, 12, 10], [8, 12, 5, 10]]
theorem j6_444444444_dec : IsDecomp (edges .s6 6) j6_444444444 := isDecomp_strip (by decide +kernel)
theorem j6_444444444_len : j6_444444444.map List.length = [4, 4, 4, 4, 4, 4, 4, 4, 4] := rfl

/-- V Table 12: `J4 → 36, 6`. -/
def j4_333333_k6 : List (List ℕ) := [[6, 9, 5, 8, 4, 7], [0, 7, 5], [1, 8, 6], [2, 9, 7], [3, 8, 7], [3, 10, 6], [8, 10, 9]]
theorem j4_333333_k6_dec : IsDecomp (edges .s6 4) j4_333333_k6 := isDecomp_strip (by decide +kernel)
theorem j4_333333_k6_side : WinIn 6 0 10 (j4_333333_k6.headD []) := by decide +kernel

/-- V Table 12: `J4 → 3, 53, 6`. -/
def j4_3555_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 3, 8, 5], [6, 1, 8, 9, 7], [7, 2, 9, 10, 8], [3, 10, 6]]
theorem j4_3555_k6_dec : IsDecomp (edges .s6 4) j4_3555_k6 := isDecomp_strip (by decide +kernel)
theorem j4_3555_k6_side : WinIn 6 0 10 (j4_3555_k6.headD []) := by decide +kernel

/-- V Table 12: `J4 → 33, 4, 5, 6`. -/
def j4_33345_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 3, 8, 5], [6, 1, 8, 7], [2, 9, 7], [3, 10, 6], [8, 10, 9]]
theorem j4_33345_k6_dec : IsDecomp (edges .s6 4) j4_33345_k6 := isDecomp_strip (by decide +kernel)
theorem j4_33345_k6_side : WinIn 6 0 10 (j4_33345_k6.headD []) := by decide +kernel

/-- V Table 12: `J4 → 42, 52, 6`. -/
def j4_4455_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 3, 8, 5], [3, 10, 8, 1, 6], [7, 2, 9, 8], [6, 10, 9, 7]]
theorem j4_4455_k6_dec : IsDecomp (edges .s6 4) j4_4455_k6 := isDecomp_strip (by decide +kernel)
theorem j4_4455_k6_side : WinIn 6 0 10 (j4_4455_k6.headD []) := by decide +kernel

/-- V Table 12: `J4 → 32, 43, 6`. -/
def j4_33444_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 8, 5], [3, 8, 1, 6], [2, 9, 7], [6, 10, 3, 7], [8, 10, 9]]
theorem j4_33444_k6_dec : IsDecomp (edges .s6 4) j4_33444_k6 := isDecomp_strip (by decide +kernel)
theorem j4_33444_k6_side : WinIn 6 0 10 (j4_33444_k6.headD []) := by decide +kernel

/-- V Table 12: `J5 → 4, 54, 6`. -/
def j5_45555_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 3, 8, 5], [1, 8, 7, 10, 6], [2, 9, 4, 11, 7], [6, 3, 10, 9, 7], [8, 10, 11, 9]]
theorem j5_45555_k6_dec : IsDecomp (edges .s6 5) j5_45555_k6 := isDecomp_strip (by decide +kernel)
theorem j5_45555_k6_side : WinIn 6 0 10 (j5_45555_k6.headD []) := by decide +kernel

/-- V Table 12: `J5 → 3, 44, 5, 6`. -/
def j5_344445_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 3, 8, 5], [6, 1, 8, 7], [2, 9, 10, 7], [3, 10, 6], [7, 11, 4, 9], [8, 10, 11, 9]]
theorem j5_344445_k6_dec : IsDecomp (edges .s6 5) j5_344445_k6 := isDecomp_strip (by decide +kernel)
theorem j5_344445_k6_side : WinIn 6 0 10 (j5_344445_k6.headD []) := by decide +kernel

/-- V Table 12: `J5 → 46, 6`. -/
def j5_444444_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 8, 5], [3, 8, 1, 6], [2, 9, 10, 7], [6, 10, 3, 7], [7, 11, 4, 9], [8, 10, 11, 9]]
theorem j5_444444_k6_dec : IsDecomp (edges .s6 5) j5_444444_k6 := isDecomp_strip (by decide +kernel)
theorem j5_444444_k6_side : WinIn 6 0 10 (j5_444444_k6.headD []) := by decide +kernel

/-- V Table 12: `J6 → 56, 6`. -/
def j6_555555_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 6, 10, 5], [3, 7, 8, 1, 6], [2, 9, 8, 11, 7], [7, 10, 11, 4, 9], [9, 11, 12, 8, 10], [5, 12, 10, 3, 8]]
theorem j6_555555_k6_dec : IsDecomp (edges .s6 6) j6_555555_k6 := isDecomp_strip (by decide +kernel)
theorem j6_555555_k6_side : WinIn 6 0 10 (j6_555555_k6.headD []) := by decide +kernel

/-- V Table 12: `J6 → 45, 52, 6`. -/
def j6_4444455_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 6, 10, 5], [3, 7, 8, 1, 6], [2, 9, 10, 7], [3, 10, 11, 8], [7, 11, 4, 9], [5, 12, 10, 8], [8, 12, 11, 9]]
theorem j6_4444455_k6_dec : IsDecomp (edges .s6 6) j6_4444455_k6 := isDecomp_strip (by decide +kernel)
theorem j6_4444455_k6_side : WinIn 6 0 10 (j6_4444455_k6.headD []) := by decide +kernel

/-- V Table 12: `J7 → 49, 6`. -/
def j7_444444444_k6 : List (List ℕ) := [[5, 9, 6, 8, 4, 7], [0, 7, 8, 5], [3, 8, 1, 6], [2, 9, 10, 7], [6, 10, 3, 7], [7, 11, 4, 9], [10, 5, 12, 11], [9, 13, 6, 11], [8, 12, 13, 11], [8, 10, 12, 9]]
theorem j7_444444444_k6_dec : IsDecomp (edges .s6 7) j7_444444444_k6 := isDecomp_strip (by decide +kernel)
theorem j7_444444444_k6_side : WinIn 6 0 10 (j7_444444444_k6.headD []) := by decide +kernel

/-- V Table 12: `J5 → 36, 5, 7∗`. -/
def j5_3333335_k7s : List (List ℕ) := [[6, 10, 11, 9, 5, 8, 7], [0, 7, 5], [3, 7, 2, 9, 6], [1, 8, 6], [4, 11, 7], [7, 10, 9], [4, 9, 8], [3, 10, 8]]
theorem j5_3333335_k7s_dec : IsDecomp (edges .s6 5) j5_3333335_k7s := isDecomp_strip (by decide +kernel)
theorem j5_3333335_k7s_side : StarM .s6 5 7 (j5_3333335_k7s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 3, 54, 7∗`. -/
def j5_35555_k7s : List (List ℕ) := [[6, 10, 11, 9, 8, 5, 7], [0, 7, 4, 9, 5], [3, 7, 8, 1, 6], [2, 9, 7], [6, 9, 10, 3, 8], [4, 11, 7, 10, 8]]
theorem j5_35555_k7s_dec : IsDecomp (edges .s6 5) j5_35555_k7s := isDecomp_strip (by decide +kernel)
theorem j5_35555_k7s_side : StarM .s6 5 7 (j5_35555_k7s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 35, 42, 7∗`. -/
def j5_3333344_k7s : List (List ℕ) := [[6, 10, 11, 9, 5, 8, 7], [0, 7, 5], [3, 8, 10, 7], [2, 9, 7], [4, 9, 8], [1, 8, 6], [3, 10, 9, 6], [4, 11, 7]]
theorem j5_3333344_k7s_dec : IsDecomp (edges .s6 5) j5_3333344_k7s := isDecomp_strip (by decide +kernel)
theorem j5_3333344_k7s_side : StarM .s6 5 7 (j5_3333344_k7s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 42, 53, 7∗`. -/
def j5_44555_k7s : List (List ℕ) := [[6, 10, 11, 9, 8, 5, 7], [0, 7, 4, 9, 5], [1, 8, 7, 9, 6], [2, 9, 10, 7], [3, 8, 4, 11, 7], [3, 10, 8, 6]]
theorem j5_44555_k7s_dec : IsDecomp (edges .s6 5) j5_44555_k7s := isDecomp_strip (by decide +kernel)
theorem j5_44555_k7s_side : StarM .s6 5 7 (j5_44555_k7s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 32, 43, 5, 7∗`. -/
def j5_334445_k7s : List (List ℕ) := [[6, 10, 11, 9, 8, 5, 7], [0, 7, 4, 9, 5], [1, 8, 6], [2, 9, 7], [3, 8, 10, 7], [3, 10, 9, 6], [7, 11, 4, 8]]
theorem j5_334445_k7s_dec : IsDecomp (edges .s6 5) j5_334445_k7s := isDecomp_strip (by decide +kernel)
theorem j5_334445_k7s_side : StarM .s6 5 7 (j5_334445_k7s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 3, 45, 7∗`. -/
def j5_344444_k7s : List (List ℕ) := [[6, 10, 11, 9, 8, 5, 7], [0, 7, 9, 5], [1, 8, 6], [4, 9, 2, 7], [3, 10, 9, 6], [7, 11, 4, 8], [3, 8, 10, 7]]
theorem j5_344444_k7s_dec : IsDecomp (edges .s6 5) j5_344444_k7s := isDecomp_strip (by decide +kernel)
theorem j5_344444_k7s_side : StarM .s6 5 7 (j5_344444_k7s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 4, 55, 7∗`. -/
def j6_455555_k7s : List (List ℕ) := [[6, 8, 9, 10, 12, 11, 7], [0, 7, 3, 8, 5], [3, 10, 8, 1, 6], [7, 9, 4, 11, 8], [2, 9, 5, 10, 7], [5, 12, 8, 4, 7], [6, 10, 11, 9]]
theorem j6_455555_k7s_dec : IsDecomp (edges .s6 6) j6_455555_k7s := isDecomp_strip (by decide +kernel)
theorem j6_455555_k7s_side : StarM .s6 6 7 (j6_455555_k7s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 46, 5, 7∗`. -/
def j6_4444445_k7s : List (List ℕ) := [[6, 8, 9, 10, 12, 11, 7], [0, 7, 3, 10, 5], [3, 8, 1, 6], [4, 11, 10, 8], [5, 12, 8, 7], [7, 10, 6, 9], [4, 9, 2, 7], [5, 9, 11, 8]]
theorem j6_4444445_k7s_dec : IsDecomp (edges .s6 6) j6_4444445_k7s := isDecomp_strip (by decide +kernel)
theorem j6_4444445_k7s_side : StarM .s6 6 7 (j6_4444445_k7s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 57, 7∗`. -/
def j7_5555555_k7s : List (List ℕ) := [[7, 9, 10, 11, 13, 12, 8], [0, 7, 6, 8, 5], [1, 8, 4, 9, 6], [3, 8, 9, 2, 7], [3, 10, 8, 11, 6], [5, 9, 11, 4, 7], [7, 11, 12, 5, 10], [6, 13, 9, 12, 10]]
theorem j7_5555555_k7s_dec : IsDecomp (edges .s6 7) j7_5555555_k7s := isDecomp_strip (by decide +kernel)
theorem j7_5555555_k7s_side : StarM .s6 7 7 (j7_5555555_k7s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 45, 53, 7∗`. -/
def j7_44444555_k7s : List (List ℕ) := [[7, 9, 10, 11, 13, 12, 8], [0, 7, 6, 8, 5], [1, 8, 4, 11, 6], [4, 9, 2, 7], [3, 10, 5, 7], [3, 8, 9, 13, 6], [8, 11, 7, 10], [6, 10, 12, 9], [5, 12, 11, 9]]
theorem j7_44444555_k7s_dec : IsDecomp (edges .s6 7) j7_44444555_k7s := isDecomp_strip (by decide +kernel)
theorem j7_44444555_k7s_side : StarM .s6 7 7 (j7_44444555_k7s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 3, 48, 7∗`. -/
def j7_344444444_k7s : List (List ℕ) := [[7, 9, 10, 11, 13, 12, 8], [0, 7, 5], [3, 8, 1, 6], [6, 10, 3, 7], [5, 10, 12, 9], [6, 11, 4, 9], [6, 13, 9, 8], [2, 9, 11, 7], [4, 8, 10, 7], [5, 12, 11, 8]]
theorem j7_344444444_k7s_dec : IsDecomp (edges .s6 7) j7_344444444_k7s := isDecomp_strip (by decide +kernel)
theorem j7_344444444_k7s_side : StarM .s6 7 7 (j7_344444444_k7s.headD []) := by decide +kernel

/-- V Table 12: `J8 → 49, 5, 7∗`. -/
def j8_4444444445_k7s : List (List ℕ) := [[8, 10, 11, 12, 14, 13, 9], [0, 7, 6, 8, 5], [3, 8, 1, 6], [5, 9, 2, 7], [3, 10, 9, 7], [7, 4, 11, 8], [6, 11, 7, 10], [6, 13, 11, 9], [4, 9, 12, 8], [10, 14, 7, 12], [5, 12, 13, 10]]
theorem j8_4444444445_k7s_dec : IsDecomp (edges .s6 8) j8_4444444445_k7s := isDecomp_strip (by decide +kernel)
theorem j8_4444444445_k7s_side : StarM .s6 8 7 (j8_4444444445_k7s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 34, 52, 8∗`. -/
def j5_333355_k8s : List (List ℕ) := [[6, 10, 8, 5, 9, 11, 4, 7], [0, 7, 5], [3, 7, 8, 1, 6], [2, 9, 7], [4, 9, 10, 3, 8], [6, 9, 8], [10, 7, 11]]
theorem j5_333355_k8s_dec : IsDecomp (edges .s6 5) j5_333355_k8s := isDecomp_strip (by decide +kernel)
theorem j5_333355_k8s_side : StarM .s6 5 8 (j5_333355_k8s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 36, 4, 8∗`. -/
def j5_3333334_k8s : List (List ℕ) := [[6, 10, 8, 5, 9, 11, 4, 7], [0, 7, 5], [1, 8, 6], [2, 9, 7], [3, 10, 9, 6], [4, 9, 8], [3, 8, 7], [10, 7, 11]]
theorem j5_3333334_k8s_dec : IsDecomp (edges .s6 5) j5_3333334_k8s := isDecomp_strip (by decide +kernel)
theorem j5_3333334_k8s_side : StarM .s6 5 8 (j5_3333334_k8s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 3, 4, 53, 8∗`. -/
def j5_34555_k8s : List (List ℕ) := [[6, 10, 8, 5, 9, 11, 4, 7], [0, 7, 5], [3, 7, 8, 1, 6], [2, 9, 10, 11, 7], [8, 3, 10, 7, 9], [4, 9, 6, 8]]
theorem j5_34555_k8s_dec : IsDecomp (edges .s6 5) j5_34555_k8s := isDecomp_strip (by decide +kernel)
theorem j5_34555_k8s_side : StarM .s6 5 8 (j5_34555_k8s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 43, 52, 8∗`. -/
def j5_44455_k8s : List (List ℕ) := [[5, 8, 6, 10, 9, 11, 4, 7], [0, 7, 8, 9, 5], [3, 8, 1, 6], [6, 9, 2, 7], [3, 10, 11, 7], [4, 9, 7, 10, 8]]
theorem j5_44455_k8s_dec : IsDecomp (edges .s6 5) j5_44455_k8s := isDecomp_strip (by decide +kernel)
theorem j5_44455_k8s_side : StarM .s6 5 8 (j5_44455_k8s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 32, 44, 8∗`. -/
def j5_334444_k8s : List (List ℕ) := [[6, 10, 8, 5, 9, 11, 4, 7], [0, 7, 5], [1, 8, 6], [2, 9, 10, 7], [3, 8, 9, 6], [7, 9, 4, 8], [3, 10, 11, 7]]
theorem j5_334444_k8s_dec : IsDecomp (edges .s6 5) j5_334444_k8s := isDecomp_strip (by decide +kernel)
theorem j5_334444_k8s_side : StarM .s6 5 8 (j5_334444_k8s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 3, 55, 8∗`. -/
def j6_355555_k8s : List (List ℕ) := [[6, 8, 9, 11, 10, 12, 5, 7], [0, 7, 3, 8, 5], [1, 8, 7, 9, 6], [2, 9, 5, 10, 7], [3, 10, 6], [9, 4, 11, 8, 10], [4, 8, 12, 11, 7]]
theorem j6_355555_k8s_dec : IsDecomp (edges .s6 6) j6_355555_k8s := isDecomp_strip (by decide +kernel)
theorem j6_355555_k8s_side : StarM .s6 6 8 (j6_355555_k8s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 42, 54, 8∗`. -/
def j6_445555_k8s : List (List ℕ) := [[6, 8, 9, 11, 10, 12, 5, 7], [0, 7, 3, 8, 5], [1, 8, 7, 10, 6], [3, 10, 5, 9, 6], [4, 11, 12, 8], [4, 9, 2, 7], [7, 11, 8, 10, 9]]
theorem j6_445555_k8s_dec : IsDecomp (edges .s6 6) j6_445555_k8s := isDecomp_strip (by decide +kernel)
theorem j6_445555_k8s_side : StarM .s6 6 8 (j6_445555_k8s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 47, 8∗`. -/
def j6_4444444_k8s : List (List ℕ) := [[6, 8, 9, 11, 10, 12, 5, 7], [0, 7, 8, 5], [3, 8, 1, 6], [4, 9, 2, 7], [3, 10, 9, 7], [4, 11, 12, 8], [5, 10, 6, 9], [8, 11, 7, 10]]
theorem j6_4444444_k8s_dec : IsDecomp (edges .s6 6) j6_4444444_k8s := isDecomp_strip (by decide +kernel)
theorem j6_4444444_k8s_side : StarM .s6 6 8 (j6_4444444_k8s.headD []) := by decide +kernel

/-- V Table 12: `J8 → 58, 8∗`. -/
def j8_55555555_k8s : List (List ℕ) := [[7, 14, 12, 13, 11, 10, 9, 8], [0, 7, 6, 8, 5], [1, 8, 4, 9, 6], [2, 9, 5, 10, 7], [3, 8, 12, 5, 7], [3, 10, 14, 13, 6], [6, 11, 9, 13, 10], [8, 11, 7, 12, 10], [4, 11, 12, 9, 7]]
theorem j8_55555555_k8s_dec : IsDecomp (edges .s6 8) j8_55555555_k8s := isDecomp_strip (by decide +kernel)
theorem j8_55555555_k8s_side : StarM .s6 8 8 (j8_55555555_k8s.headD []) := by decide +kernel

/-- V Table 12: `J8 → 410, 8∗`. -/
def j8_4444444444_k8s : List (List ℕ) := [[7, 14, 12, 13, 11, 10, 9, 8], [0, 7, 9, 5], [3, 8, 1, 6], [6, 9, 2, 7], [3, 10, 5, 7], [4, 11, 6, 8], [4, 9, 11, 7], [5, 12, 11, 8], [8, 12, 7, 10], [10, 13, 9, 12], [6, 13, 14, 10]]
theorem j8_4444444444_k8s_dec : IsDecomp (edges .s6 8) j8_4444444444_k8s := isDecomp_strip (by decide +kernel)
theorem j8_4444444444_k8s_side : StarM .s6 8 8 (j8_4444444444_k8s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 37, 9∗`. -/
def j5_3333333_k9s : List (List ℕ) := [[6, 3, 10, 8, 5, 9, 11, 4, 7], [0, 7, 5], [1, 8, 6], [2, 9, 7], [3, 8, 7], [4, 9, 8], [9, 6, 10], [10, 7, 11]]
theorem j5_3333333_k9s_dec : IsDecomp (edges .s6 5) j5_3333333_k9s := isDecomp_strip (by decide +kernel)
theorem j5_3333333_k9s_side : StarM .s6 5 9 (j5_3333333_k9s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 32, 53, 9∗`. -/
def j5_33555_k9s : List (List ℕ) := [[6, 3, 10, 8, 5, 9, 11, 4, 7], [0, 7, 5], [1, 8, 7, 9, 6], [3, 8, 9, 2, 7], [4, 9, 10, 6, 8], [10, 7, 11]]
theorem j5_33555_k9s_dec : IsDecomp (edges .s6 5) j5_33555_k9s := isDecomp_strip (by decide +kernel)
theorem j5_33555_k9s_side : StarM .s6 5 9 (j5_33555_k9s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 3, 42, 52, 9∗`. -/
def j5_34455_k9s : List (List ℕ) := [[6, 3, 10, 8, 5, 9, 11, 4, 7], [0, 7, 5], [1, 8, 7, 10, 6], [3, 8, 9, 2, 7], [4, 9, 6, 8], [7, 11, 10, 9]]
theorem j5_34455_k9s_dec : IsDecomp (edges .s6 5) j5_34455_k9s := isDecomp_strip (by decide +kernel)
theorem j5_34455_k9s_side : StarM .s6 5 9 (j5_34455_k9s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 33, 43, 9∗`. -/
def j5_333444_k9s : List (List ℕ) := [[6, 10, 3, 8, 5, 9, 11, 4, 7], [0, 7, 5], [2, 9, 10, 7], [4, 9, 8], [3, 7, 9, 6], [1, 8, 6], [7, 11, 10, 8]]
theorem j5_333444_k9s_dec : IsDecomp (edges .s6 5) j5_333444_k9s := isDecomp_strip (by decide +kernel)
theorem j5_333444_k9s_side : StarM .s6 5 9 (j5_333444_k9s.headD []) := by decide +kernel

/-- V Table 12: `J5 → 44, 5, 9∗`. -/
def j5_44445_k9s : List (List ℕ) := [[3, 8, 5, 7, 4, 11, 9, 10, 6], [0, 7, 2, 9, 5], [1, 8, 9, 6], [7, 9, 4, 8], [6, 8, 10, 7], [3, 10, 11, 7]]
theorem j5_44445_k9s_dec : IsDecomp (edges .s6 5) j5_44445_k9s := isDecomp_strip (by decide +kernel)
theorem j5_44445_k9s_side : StarM .s6 5 9 (j5_44445_k9s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 43, 53, 9∗`. -/
def j6_444555_k9s : List (List ℕ) := [[6, 8, 4, 9, 11, 10, 12, 5, 7], [0, 7, 3, 8, 5], [3, 10, 8, 1, 6], [5, 10, 6, 9], [8, 12, 11, 7, 9], [2, 9, 10, 7], [7, 4, 11, 8]]
theorem j6_444555_k9s_dec : IsDecomp (edges .s6 6) j6_444555_k9s := isDecomp_strip (by decide +kernel)
theorem j6_444555_k9s_side : StarM .s6 6 9 (j6_444555_k9s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 3, 46, 9∗`. -/
def j6_3444444_k9s : List (List ℕ) := [[6, 8, 4, 11, 9, 10, 12, 5, 7], [4, 9, 2, 7], [1, 8, 10, 6], [3, 8, 9, 6], [7, 9, 5, 8], [0, 7, 10, 5], [3, 10, 11, 7], [11, 8, 12]]
theorem j6_3444444_k9s_dec : IsDecomp (edges .s6 6) j6_3444444_k9s := isDecomp_strip (by decide +kernel)
theorem j6_3444444_k9s_side : StarM .s6 6 9 (j6_3444444_k9s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 3, 56, 9∗`. -/
def j7_3555555_k9s : List (List ℕ) := [[6, 13, 11, 12, 10, 9, 8, 5, 7], [0, 7, 3, 10, 5], [1, 8, 7, 9, 6], [2, 9, 4, 11, 7], [3, 8, 10, 11, 6], [4, 8, 6, 10, 7], [5, 12, 8, 11, 9], [12, 9, 13]]
theorem j7_3555555_k9s_dec : IsDecomp (edges .s6 7) j7_3555555_k9s := isDecomp_strip (by decide +kernel)
theorem j7_3555555_k9s_side : StarM .s6 7 9 (j7_3555555_k9s.headD []) := by decide +kernel

/-- V Table 12: `J9 → 59, 9∗`. -/
def j9_555555555_k9s : List (List ℕ) := [[7, 9, 10, 11, 12, 14, 13, 15, 8], [0, 7, 6, 8, 5], [1, 8, 4, 9, 6], [3, 8, 9, 2, 7], [3, 10, 8, 11, 6], [5, 9, 11, 4, 7], [5, 12, 8, 13, 10], [6, 13, 9, 12, 10], [12, 7, 14, 11, 13], [7, 11, 15, 14, 10]]
theorem j9_555555555_k9s_dec : IsDecomp (edges .s6 9) j9_555555555_k9s := isDecomp_strip (by decide +kernel)
theorem j9_555555555_k9s_side : StarM .s6 9 9 (j9_555555555_k9s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 37, 5, 10∗`. -/
def j6_33333335_k10s : List (List ℕ) := [[6, 3, 8, 4, 9, 11, 10, 12, 5, 7], [0, 7, 3, 10, 5], [1, 8, 6], [2, 9, 7], [4, 11, 7], [7, 10, 8], [8, 5, 9], [9, 6, 10], [11, 8, 12]]
theorem j6_33333335_k10s_dec : IsDecomp (edges .s6 6) j6_33333335_k10s := isDecomp_strip (by decide +kernel)
theorem j6_33333335_k10s_side : StarM .s6 6 10 (j6_33333335_k10s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 32, 54, 10∗`. -/
def j6_335555_k10s : List (List ℕ) := [[6, 3, 8, 4, 9, 11, 10, 12, 5, 7], [0, 7, 3, 10, 5], [1, 8, 7, 9, 6], [2, 9, 8, 10, 7], [4, 11, 7], [6, 10, 9, 5, 8], [11, 8, 12]]
theorem j6_335555_k10s_dec : IsDecomp (edges .s6 6) j6_335555_k10s := isDecomp_strip (by decide +kernel)
theorem j6_335555_k10s_side : StarM .s6 6 10 (j6_335555_k10s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 36, 42, 10∗`. -/
def j6_33333344_k10s : List (List ℕ) := [[6, 3, 8, 4, 9, 11, 10, 12, 5, 7], [0, 7, 8, 5], [1, 8, 6], [2, 9, 7], [3, 10, 7], [4, 11, 7], [8, 10, 5, 9], [9, 6, 10], [11, 8, 12]]
theorem j6_33333344_k10s_dec : IsDecomp (edges .s6 6) j6_33333344_k10s := isDecomp_strip (by decide +kernel)
theorem j6_33333344_k10s_side : StarM .s6 6 10 (j6_33333344_k10s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 3, 42, 53, 10∗`. -/
def j6_344555_k10s : List (List ℕ) := [[6, 3, 8, 4, 9, 11, 10, 12, 5, 7], [0, 7, 3, 10, 5], [1, 8, 6], [2, 9, 8, 11, 7], [7, 4, 11, 12, 8], [5, 9, 10, 8], [7, 10, 6, 9]]
theorem j6_344555_k10s_dec : IsDecomp (edges .s6 6) j6_344555_k10s := isDecomp_strip (by decide +kernel)
theorem j6_344555_k10s_side : StarM .s6 6 10 (j6_344555_k10s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 44, 52, 10∗`. -/
def j6_444455_k10s : List (List ℕ) := [[6, 3, 8, 4, 9, 11, 10, 12, 5, 7], [0, 7, 3, 10, 5], [1, 8, 10, 6], [4, 11, 8, 9, 7], [6, 9, 5, 8], [2, 9, 10, 7], [7, 11, 12, 8]]
theorem j6_444455_k10s_dec : IsDecomp (edges .s6 6) j6_444455_k10s := isDecomp_strip (by decide +kernel)
theorem j6_444455_k10s_side : StarM .s6 6 10 (j6_444455_k10s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 32, 45, 10∗`. -/
def j6_3344444_k10s : List (List ℕ) := [[6, 3, 8, 4, 9, 11, 10, 12, 5, 7], [0, 7, 9, 5], [3, 10, 8, 7], [4, 11, 7], [2, 9, 10, 7], [6, 10, 5, 8], [1, 8, 9, 6], [11, 8, 12]]
theorem j6_3344444_k10s_dec : IsDecomp (edges .s6 6) j6_3344444_k10s := isDecomp_strip (by decide +kernel)
theorem j6_3344444_k10s_side : StarM .s6 6 10 (j6_3344444_k10s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 43, 54, 10∗`. -/
def j7_4445555_k10s : List (List ℕ) := [[6, 13, 11, 12, 10, 9, 4, 8, 5, 7], [0, 7, 3, 10, 5], [1, 8, 7, 9, 6], [2, 9, 8, 11, 7], [4, 11, 10, 7], [5, 12, 13, 9], [3, 8, 10, 6], [6, 11, 9, 12, 8]]
theorem j7_4445555_k10s_dec : IsDecomp (edges .s6 7) j7_4445555_k10s := isDecomp_strip (by decide +kernel)
theorem j7_4445555_k10s_side : StarM .s6 7 10 (j7_4445555_k10s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 48, 10∗`. -/
def j7_44444444_k10s : List (List ℕ) := [[6, 13, 11, 12, 10, 9, 4, 8, 5, 7], [0, 7, 10, 5], [7, 4, 11, 8], [3, 8, 9, 7], [2, 9, 11, 7], [1, 8, 10, 6], [3, 10, 11, 6], [6, 9, 12, 8], [5, 12, 13, 9]]
theorem j7_44444444_k10s_dec : IsDecomp (edges .s6 7) j7_44444444_k10s := isDecomp_strip (by decide +kernel)
theorem j7_44444444_k10s_side : StarM .s6 7 10 (j7_44444444_k10s.headD []) := by decide +kernel

/-- V Table 12: `J8 → 3, 57, 10∗`. -/
def j8_35555555_k10s : List (List ℕ) := [[6, 8, 9, 5, 10, 11, 13, 12, 14, 7], [0, 7, 3, 8, 5], [1, 8, 7, 9, 6], [2, 9, 10, 12, 7], [3, 10, 14, 13, 6], [5, 12, 9, 4, 7], [4, 11, 8], [8, 12, 11, 7, 10], [6, 11, 9, 13, 10]]
theorem j8_35555555_k10s_dec : IsDecomp (edges .s6 8) j8_35555555_k10s := isDecomp_strip (by decide +kernel)
theorem j8_35555555_k10s_side : StarM .s6 8 10 (j8_35555555_k10s.headD []) := by decide +kernel

/-- V Table 12: `J10 → 510, 10∗`. -/
def j10_5555555555_k10s : List (List ℕ) := [[7, 10, 11, 12, 13, 15, 14, 16, 9, 8], [0, 7, 6, 8, 5], [1, 8, 4, 9, 6], [2, 9, 5, 12, 7], [3, 7, 5, 10, 6], [3, 10, 9, 11, 8], [4, 11, 13, 9, 7], [7, 14, 13, 6, 11], [8, 12, 9, 14, 10], [10, 13, 8, 15, 12], [12, 16, 15, 11, 14]]
theorem j10_5555555555_k10s_dec : IsDecomp (edges .s6 10) j10_5555555555_k10s := isDecomp_strip (by decide +kernel)
theorem j10_5555555555_k10s_side : StarM .s6 10 10 (j10_5555555555_k10s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 35, 52, 11∗`. -/
def j6_3333355_k11s : List (List ℕ) := [[3, 8, 4, 11, 10, 12, 5, 7, 2, 9, 6], [0, 7, 6, 10, 5], [1, 8, 6], [5, 9, 11, 12, 8], [4, 9, 7], [7, 11, 8], [3, 10, 7], [8, 10, 9]]
theorem j6_3333355_k11s_dec : IsDecomp (edges .s6 6) j6_3333355_k11s := isDecomp_strip (by decide +kernel)
theorem j6_3333355_k11s_side : StarM .s6 6 11 (j6_3333355_k11s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 55, 11∗`. -/
def j6_55555_k11s : List (List ℕ) := [[3, 8, 4, 11, 10, 12, 5, 7, 2, 9, 6], [0, 7, 6, 8, 5], [1, 8, 7, 10, 6], [3, 10, 9, 4, 7], [8, 12, 11, 7, 9], [5, 10, 8, 11, 9]]
theorem j6_55555_k11s_dec : IsDecomp (edges .s6 6) j6_55555_k11s := isDecomp_strip (by decide +kernel)
theorem j6_55555_k11s_side : StarM .s6 6 11 (j6_55555_k11s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 37, 4, 11∗`. -/
def j6_33333334_k11s : List (List ℕ) := [[3, 10, 12, 5, 8, 11, 4, 7, 2, 9, 6], [0, 7, 5], [6, 10, 7], [1, 8, 6], [3, 8, 7], [4, 9, 8], [5, 10, 9], [7, 11, 9], [8, 12, 11, 10]]
theorem j6_33333334_k11s_dec : IsDecomp (edges .s6 6) j6_33333334_k11s := isDecomp_strip (by decide +kernel)
theorem j6_33333334_k11s_side : StarM .s6 6 11 (j6_33333334_k11s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 33, 44, 11∗`. -/
def j6_3334444_k11s : List (List ℕ) := [[3, 8, 4, 11, 10, 12, 5, 7, 2, 9, 6], [0, 7, 8, 5], [1, 8, 6], [3, 10, 9, 7], [6, 10, 7], [4, 9, 11, 7], [8, 10, 5, 9], [11, 8, 12]]
theorem j6_3334444_k11s_dec : IsDecomp (edges .s6 6) j6_3334444_k11s := isDecomp_strip (by decide +kernel)
theorem j6_3334444_k11s_side : StarM .s6 6 11 (j6_3334444_k11s.headD []) := by decide +kernel

/-- V Table 12: `J6 → 45, 5, 11∗`. -/
def j6_444445_k11s : List (List ℕ) := [[3, 8, 4, 11, 10, 12, 5, 7, 2, 9, 6], [0, 7, 3, 10, 5], [1, 8, 10, 6], [4, 9, 10, 7], [7, 9, 5, 8], [6, 8, 11, 7], [8, 12, 11, 9]]
theorem j6_444445_k11s_dec : IsDecomp (edges .s6 6) j6_444445_k11s := isDecomp_strip (by decide +kernel)
theorem j6_444445_k11s_side : StarM .s6 6 11 (j6_444445_k11s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 3, 47, 11∗`. -/
def j7_34444444_k11s : List (List ℕ) := [[6, 13, 11, 12, 10, 5, 9, 4, 8, 3, 7], [0, 7, 8, 5], [3, 10, 8, 6], [1, 8, 11, 6], [4, 11, 7], [2, 9, 10, 7], [5, 12, 9, 7], [6, 10, 11, 9], [8, 12, 13, 9]]
theorem j7_34444444_k11s_dec : IsDecomp (edges .s6 7) j7_34444444_k11s := isDecomp_strip (by decide +kernel)
theorem j7_34444444_k11s_side : StarM .s6 7 11 (j7_34444444_k11s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 310, 12∗`. -/
def j7_3333333333_k12s : List (List ℕ) := [[3, 7, 2, 9, 10, 5, 12, 8, 4, 11, 13, 6], [3, 10, 8], [1, 8, 6], [0, 7, 5], [4, 9, 7], [7, 11, 8], [6, 10, 7], [8, 5, 9], [6, 11, 9], [10, 12, 11], [12, 9, 13]]
theorem j7_3333333333_k12s_dec : IsDecomp (edges .s6 7) j7_3333333333_k12s := isDecomp_strip (by decide +kernel)
theorem j7_3333333333_k12s_side : StarM .s6 7 12 (j7_3333333333_k12s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 35, 53, 12∗`. -/
def j7_33333555_k12s : List (List ℕ) := [[6, 13, 11, 4, 8, 3, 10, 12, 5, 9, 2, 7], [0, 7, 5], [3, 7, 8, 1, 6], [4, 9, 7], [6, 10, 11, 9, 8], [5, 10, 8], [9, 6, 11, 7, 10], [11, 8, 12], [12, 9, 13]]
theorem j7_33333555_k12s_dec : IsDecomp (edges .s6 7) j7_33333555_k12s := isDecomp_strip (by decide +kernel)
theorem j7_33333555_k12s_side : StarM .s6 7 12 (j7_33333555_k12s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 56, 12∗`. -/
def j7_555555_k12s : List (List ℕ) := [[6, 13, 11, 4, 8, 3, 10, 12, 5, 9, 2, 7], [0, 7, 8, 10, 5], [1, 8, 9, 10, 6], [3, 7, 5, 8, 6], [4, 9, 11, 10, 7], [7, 11, 8, 12, 9], [6, 11, 12, 13, 9]]
theorem j7_555555_k12s_dec : IsDecomp (edges .s6 7) j7_555555_k12s := isDecomp_strip (by decide +kernel)
theorem j7_555555_k12s_side : StarM .s6 7 12 (j7_555555_k12s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 45, 52, 12∗`. -/
def j7_4444455_k12s : List (List ℕ) := [[6, 13, 11, 4, 8, 3, 10, 12, 5, 9, 2, 7], [0, 7, 8, 10, 5], [1, 8, 9, 6], [4, 9, 10, 7], [3, 7, 11, 6], [5, 8, 12, 9, 7], [6, 10, 11, 8], [9, 13, 12, 11]]
theorem j7_4444455_k12s_dec : IsDecomp (edges .s6 7) j7_4444455_k12s := isDecomp_strip (by decide +kernel)
theorem j7_4444455_k12s_side : StarM .s6 7 12 (j7_4444455_k12s.headD []) := by decide +kernel

/-- V Table 12: `J7 → 32, 46, 12∗`. -/
def j7_33444444_k12s : List (List ℕ) := [[6, 13, 11, 4, 8, 3, 10, 12, 5, 9, 2, 7], [0, 7, 5], [1, 8, 6], [3, 7, 9, 6], [7, 4, 9, 8], [5, 10, 11, 8], [6, 11, 7, 10], [9, 12, 8, 10], [9, 13, 12, 11]]
theorem j7_33444444_k12s_dec : IsDecomp (edges .s6 7) j7_33444444_k12s := isDecomp_strip (by decide +kernel)
theorem j7_33444444_k12s_side : StarM .s6 7 12 (j7_33444444_k12s.headD []) := by decide +kernel

/-- V Table 12: `J8 → 44, 54, 12∗`. -/
def j8_44445555_k12s : List (List ℕ) := [[6, 3, 8, 4, 9, 5, 10, 11, 13, 12, 14, 7], [0, 7, 8, 12, 5], [1, 8, 9, 10, 6], [4, 11, 9, 2, 7], [5, 8, 11, 7], [6, 11, 12, 9], [6, 13, 14, 10, 8], [3, 10, 12, 7], [7, 10, 13, 9]]
theorem j8_44445555_k12s_dec : IsDecomp (edges .s6 8) j8_44445555_k12s := isDecomp_strip (by decide +kernel)
theorem j8_44445555_k12s_side : StarM .s6 8 12 (j8_44445555_k12s.headD []) := by decide +kernel

/-- V Table 12: `J8 → 49, 12∗`. -/
def j8_444444444_k12s : List (List ℕ) := [[6, 3, 8, 4, 9, 5, 10, 11, 13, 12, 14, 7], [0, 7, 8, 5], [1, 8, 11, 6], [5, 12, 11, 7], [2, 9, 10, 7], [4, 11, 9, 7], [3, 10, 12, 7], [6, 9, 12, 8], [8, 10, 13, 9], [6, 13, 14, 10]]
theorem j8_444444444_k12s_dec : IsDecomp (edges .s6 8) j8_444444444_k12s := isDecomp_strip (by decide +kernel)
theorem j8_444444444_k12s_side : StarM .s6 8 12 (j8_444444444_k12s.headD []) := by decide +kernel

end Alspach.JFW.Sof6
