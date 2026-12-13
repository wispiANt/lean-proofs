module

public import Alspach.SofCheck

@[expose] public section

/-!
# Strip S3: V appendix Table for `J_n` (generated from V's tables)

Every entry is checked by `decide +kernel` (`checkCover`/`checkPlus`, `Alspach/SofCheck.lean`).
Repaired misprints of V (the printed cycles double-cover edges): J+ 6 34, 6+∗; J+ 7 53, 6+.
-/

namespace Alspach.JFW.Sof3

/-- V Table 3: `J1 → 3`. -/
def j1_3 : List (List ℕ) := [[0, 1, 3]]
theorem j1_3_dec : IsDecomp (edges .s3 1) j1_3 := isDecomp_strip (by decide +kernel)
theorem j1_3_len : j1_3.map List.length = [3] := rfl

/-- V Table 3: `J3 → 4, 5`. -/
def j3_45 : List (List ℕ) := [[0, 1, 4, 2, 3], [1, 2, 5, 3]]
theorem j3_45_dec : IsDecomp (edges .s3 3) j3_45 := isDecomp_strip (by decide +kernel)
theorem j3_45_len : j3_45.map List.length = [5, 4] := rfl

/-- V Table 3: `J4 → 43`. -/
def j4_444 : List (List ℕ) := [[0, 1, 2, 3], [1, 3, 6, 4], [2, 4, 3, 5]]
theorem j4_444_dec : IsDecomp (edges .s3 4) j4_444 := isDecomp_strip (by decide +kernel)
theorem j4_444_len : j4_444.map List.length = [4, 4, 4] := rfl

/-- V Table 3: `J5 → 53`. -/
def j5_555 : List (List ℕ) := [[0, 1, 4, 2, 3], [1, 2, 5, 4, 3], [3, 6, 4, 7, 5]]
theorem j5_555_dec : IsDecomp (edges .s3 5) j5_555 := isDecomp_strip (by decide +kernel)
theorem j5_555_len : j5_555.map List.length = [5, 5, 5] := rfl

/-- V Table 3: `J3 → 3, 6`. -/
def j3_3_k6 : List (List ℕ) := [[0, 1, 4, 2, 5, 3], [1, 2, 3]]
theorem j3_3_k6_dec : IsDecomp (edges .s3 3) j3_3_k6 := isDecomp_strip (by decide +kernel)
theorem j3_3_k6_side : KPrefix 6 (j3_3_k6.headD []) := by decide +kernel

/-- V Table 3: `J5 → 4, 5, 6`. -/
def j5_45_k6 : List (List ℕ) := [[0, 1, 4, 5, 2, 3], [1, 2, 4, 3], [3, 6, 4, 7, 5]]
theorem j5_45_k6_dec : IsDecomp (edges .s3 5) j5_45_k6 := isDecomp_strip (by decide +kernel)
theorem j5_45_k6_side : KPrefix 6 (j5_45_k6.headD []) := by decide +kernel

/-- V Table 3: `J6 → 43, 6`. -/
def j6_444_k6 : List (List ℕ) := [[0, 1, 4, 5, 2, 3], [1, 2, 4, 3], [3, 6, 8, 5], [4, 7, 5, 6]]
theorem j6_444_k6_dec : IsDecomp (edges .s3 6) j6_444_k6 := isDecomp_strip (by decide +kernel)
theorem j6_444_k6_side : KPrefix 6 (j6_444_k6.headD []) := by decide +kernel

/-- V Table 3: `J7 → 53, 6`. -/
def j7_555_k6 : List (List ℕ) := [[0, 1, 4, 5, 2, 3], [1, 2, 4, 6, 3], [3, 4, 7, 6, 5], [5, 8, 6, 9, 7]]
theorem j7_555_k6_dec : IsDecomp (edges .s3 7) j7_555_k6 := isDecomp_strip (by decide +kernel)
theorem j7_555_k6_side : KPrefix 6 (j7_555_k6.headD []) := by decide +kernel

/-- V Table 3: `J5 → 42, 7`. -/
def j5_44_k7 : List (List ℕ) := [[0, 1, 2, 5, 4, 6, 3], [1, 4, 2, 3], [3, 4, 7, 5]]
theorem j5_44_k7_dec : IsDecomp (edges .s3 5) j5_44_k7 := isDecomp_strip (by decide +kernel)
theorem j5_44_k7_side : KPrefix 7 (j5_44_k7.headD []) := by decide +kernel

/-- V Table 3: `J5 → 3, 5, 7`. -/
def j5_35_k7 : List (List ℕ) := [[0, 1, 2, 5, 4, 6, 3], [1, 4, 3], [2, 3, 5, 7, 4]]
theorem j5_35_k7_dec : IsDecomp (edges .s3 5) j5_35_k7 := isDecomp_strip (by decide +kernel)
theorem j5_35_k7_side : KPrefix 7 (j5_35_k7.headD []) := by decide +kernel

/-- V Table 3: `J7 → 4, 52, 7`. -/
def j7_455_k7 : List (List ℕ) := [[0, 1, 4, 6, 5, 2, 3], [1, 2, 4, 3], [4, 5, 8, 6, 7], [3, 6, 9, 7, 5]]
theorem j7_455_k7_dec : IsDecomp (edges .s3 7) j7_455_k7 := isDecomp_strip (by decide +kernel)
theorem j7_455_k7_side : KPrefix 7 (j7_455_k7.headD []) := by decide +kernel

/-- V Table 3: `J9 → 54, 7`. -/
def j9_5555_k7 : List (List ℕ) := [[0, 1, 4, 6, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 7, 8, 6], [5, 8, 9, 6, 7], [7, 10, 8, 11, 9]]
theorem j9_5555_k7_dec : IsDecomp (edges .s3 9) j9_5555_k7 := isDecomp_strip (by decide +kernel)
theorem j9_5555_k7_side : KPrefix 7 (j9_5555_k7.headD []) := by decide +kernel

/-- V Table 3: `J7 → 42, 5, 8`. -/
def j7_445_k8 : List (List ℕ) := [[0, 1, 4, 7, 6, 5, 2, 3], [1, 2, 4, 3], [5, 8, 6, 9, 7], [3, 6, 4, 5]]
theorem j7_445_k8_dec : IsDecomp (edges .s3 7) j7_445_k8 := isDecomp_strip (by decide +kernel)
theorem j7_445_k8_side : KPrefix 8 (j7_445_k8.headD []) := by decide +kernel

/-- V Table 3: `J7 → 3, 52, 8`. -/
def j7_355_k8 : List (List ℕ) := [[0, 1, 4, 7, 6, 5, 2, 3], [1, 2, 4, 6, 3], [3, 4, 5], [5, 8, 6, 9, 7]]
theorem j7_355_k8_dec : IsDecomp (edges .s3 7) j7_355_k8 := isDecomp_strip (by decide +kernel)
theorem j7_355_k8_side : KPrefix 8 (j7_355_k8.headD []) := by decide +kernel

/-- V Table 3: `J7 → 33, 4, 8`. -/
def j7_3334_k8 : List (List ℕ) := [[0, 1, 4, 2, 5, 7, 6, 3], [1, 2, 3], [3, 4, 5], [4, 7, 9, 6], [5, 6, 8]]
theorem j7_3334_k8_dec : IsDecomp (edges .s3 7) j7_3334_k8 := isDecomp_strip (by decide +kernel)
theorem j7_3334_k8_side : KPrefix 8 (j7_3334_k8.headD []) := by decide +kernel

/-- V Table 3: `J8 → 44, 8`. -/
def j8_4444_k8 : List (List ℕ) := [[0, 1, 4, 7, 6, 5, 2, 3], [1, 2, 4, 3], [3, 6, 4, 5], [6, 9, 7, 8], [5, 8, 10, 7]]
theorem j8_4444_k8_dec : IsDecomp (edges .s3 8) j8_4444_k8 := isDecomp_strip (by decide +kernel)
theorem j8_4444_k8_side : KPrefix 8 (j8_4444_k8.headD []) := by decide +kernel

/-- V Table 3: `J9 → 4, 53, 8`. -/
def j9_4555_k8 : List (List ℕ) := [[0, 1, 4, 6, 7, 5, 2, 3], [1, 2, 4, 3], [4, 5, 6, 8, 7], [3, 6, 9, 8, 5], [7, 10, 8, 11, 9]]
theorem j9_4555_k8_dec : IsDecomp (edges .s3 9) j9_4555_k8 := isDecomp_strip (by decide +kernel)
theorem j9_4555_k8_side : KPrefix 8 (j9_4555_k8.headD []) := by decide +kernel

/-- V Table 3: `J11 → 55, 8`. -/
def j11_55555_k8 : List (List ℕ) := [[0, 1, 4, 6, 7, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 7, 8, 6], [5, 6, 9, 10, 8], [7, 10, 11, 8, 9], [9, 12, 10, 13, 11]]
theorem j11_55555_k8_dec : IsDecomp (edges .s3 11) j11_55555_k8 := isDecomp_strip (by decide +kernel)
theorem j11_55555_k8_side : KPrefix 8 (j11_55555_k8.headD []) := by decide +kernel

/-- V Table 3: `J8 → 53, 9`. -/
def j8_555_k9 : List (List ℕ) := [[0, 1, 4, 6, 7, 8, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 7, 5, 6], [6, 9, 7, 10, 8]]
theorem j8_555_k9_dec : IsDecomp (edges .s3 8) j8_555_k9 := isDecomp_strip (by decide +kernel)
theorem j8_555_k9_side : KPrefix 9 (j8_555_k9.headD []) := by decide +kernel

/-- V Table 3: `J8 → 3, 43, 9`. -/
def j8_3444_k9 : List (List ℕ) := [[0, 1, 4, 7, 8, 6, 5, 2, 3], [1, 2, 4, 3], [3, 6, 4, 5], [6, 7, 9], [5, 8, 10, 7]]
theorem j8_3444_k9_dec : IsDecomp (edges .s3 8) j8_3444_k9 := isDecomp_strip (by decide +kernel)
theorem j8_3444_k9_side : KPrefix 9 (j8_3444_k9.headD []) := by decide +kernel

/-- V Table 3: `J8 → 32, 4, 5, 9`. -/
def j8_3345_k9 : List (List ℕ) := [[0, 1, 4, 2, 5, 8, 7, 6, 3], [1, 2, 3], [3, 4, 5], [4, 7, 5, 6], [6, 9, 7, 10, 8]]
theorem j8_3345_k9_dec : IsDecomp (edges .s3 8) j8_3345_k9 := isDecomp_strip (by decide +kernel)
theorem j8_3345_k9_side : KPrefix 9 (j8_3345_k9.headD []) := by decide +kernel

/-- V Table 3: `J8 → 35, 9`. -/
def j8_33333_k9 : List (List ℕ) := [[0, 1, 2, 4, 7, 5, 8, 6, 3], [2, 3, 5], [1, 4, 3], [4, 5, 6], [6, 7, 9], [7, 8, 10]]
theorem j8_33333_k9_dec : IsDecomp (edges .s3 8) j8_33333_k9 := isDecomp_strip (by decide +kernel)
theorem j8_33333_k9_side : KPrefix 9 (j8_33333_k9.headD []) := by decide +kernel

/-- V Table 3: `J9 → 42, 52, 9`. -/
def j9_4455_k9 : List (List ℕ) := [[0, 1, 4, 6, 8, 7, 5, 2, 3], [1, 2, 4, 3], [4, 5, 6, 7], [3, 6, 9, 8, 5], [7, 10, 8, 11, 9]]
theorem j9_4455_k9_dec : IsDecomp (edges .s3 9) j9_4455_k9 := isDecomp_strip (by decide +kernel)
theorem j9_4455_k9_side : KPrefix 9 (j9_4455_k9.headD []) := by decide +kernel

/-- V Table 3: `J10 → 44, 5, 9`. -/
def j10_44445_k9 : List (List ℕ) := [[0, 1, 4, 6, 8, 7, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 7, 6], [5, 6, 9, 8], [7, 10, 12, 9], [8, 11, 9, 10]]
theorem j10_44445_k9_dec : IsDecomp (edges .s3 10) j10_44445_k9 := isDecomp_strip (by decide +kernel)
theorem j10_44445_k9_side : KPrefix 9 (j10_44445_k9.headD []) := by decide +kernel

/-- V Table 3: `J11 → 46, 9`. -/
def j11_444444_k9 : List (List ℕ) := [[0, 1, 4, 7, 6, 8, 5, 2, 3], [1, 2, 4, 3], [3, 6, 4, 5], [5, 6, 9, 7], [7, 8, 9, 10], [8, 11, 13, 10], [9, 12, 10, 11]]
theorem j11_444444_k9_dec : IsDecomp (edges .s3 11) j11_444444_k9 := isDecomp_strip (by decide +kernel)
theorem j11_444444_k9_side : KPrefix 9 (j11_444444_k9.headD []) := by decide +kernel

/-- V Table 3: `J9 → 43, 5, 10`. -/
def j9_4445_k10 : List (List ℕ) := [[0, 1, 4, 6, 9, 8, 7, 5, 2, 3], [1, 2, 4, 3], [4, 5, 6, 7], [3, 6, 8, 5], [7, 10, 8, 11, 9]]
theorem j9_4445_k10_dec : IsDecomp (edges .s3 9) j9_4445_k10 := isDecomp_strip (by decide +kernel)
theorem j9_4445_k10_side : KPrefix 10 (j9_4445_k10.headD []) := by decide +kernel

/-- V Table 3: `J9 → 3, 4, 52, 10`. -/
def j9_3455_k10 : List (List ℕ) := [[0, 1, 4, 2, 5, 7, 8, 9, 6, 3], [1, 2, 3], [3, 4, 7, 6, 5], [4, 5, 8, 6], [7, 10, 8, 11, 9]]
theorem j9_3455_k10_dec : IsDecomp (edges .s3 9) j9_3455_k10 := isDecomp_strip (by decide +kernel)
theorem j9_3455_k10_side : KPrefix 10 (j9_3455_k10.headD []) := by decide +kernel

/-- V Table 3: `J9 → 33, 42, 10`. -/
def j9_33344_k10 : List (List ℕ) := [[0, 1, 4, 2, 5, 8, 9, 7, 6, 3], [1, 2, 3], [3, 4, 7, 5], [4, 5, 6], [7, 8, 10], [6, 9, 11, 8]]
theorem j9_33344_k10_dec : IsDecomp (edges .s3 9) j9_33344_k10 := isDecomp_strip (by decide +kernel)
theorem j9_33344_k10_side : KPrefix 10 (j9_33344_k10.headD []) := by decide +kernel

/-- V Table 3: `J9 → 34, 5, 10`. -/
def j9_33335_k10 : List (List ℕ) := [[0, 1, 4, 2, 5, 7, 8, 9, 6, 3], [1, 2, 3], [3, 4, 5], [4, 7, 6], [5, 6, 8], [7, 10, 8, 11, 9]]
theorem j9_33335_k10_dec : IsDecomp (edges .s3 9) j9_33335_k10 := isDecomp_strip (by decide +kernel)
theorem j9_33335_k10_side : KPrefix 10 (j9_33335_k10.headD []) := by decide +kernel

/-- V Table 3: `J10 → 54, 10`. -/
def j10_5555_k10 : List (List ℕ) := [[0, 1, 4, 6, 9, 7, 8, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 7, 5, 6], [6, 7, 10, 9, 8], [8, 11, 9, 12, 10]]
theorem j10_5555_k10_dec : IsDecomp (edges .s3 10) j10_5555_k10 := isDecomp_strip (by decide +kernel)
theorem j10_5555_k10_side : KPrefix 10 (j10_5555_k10.headD []) := by decide +kernel

/-- V Table 3: `J10 → 45, 10`. -/
def j10_44444_k10 : List (List ℕ) := [[0, 1, 4, 6, 9, 8, 7, 5, 2, 3], [1, 2, 4, 3], [3, 6, 8, 5], [4, 5, 6, 7], [7, 10, 12, 9], [8, 11, 9, 10]]
theorem j10_44444_k10_dec : IsDecomp (edges .s3 10) j10_44444_k10 := isDecomp_strip (by decide +kernel)
theorem j10_44444_k10_side : KPrefix 10 (j10_44444_k10.headD []) := by decide +kernel

/-- V Table 3: `J11 → 42, 53, 10`. -/
def j11_44555_k10 : List (List ℕ) := [[0, 1, 4, 6, 9, 7, 8, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 7, 5, 6], [6, 7, 10, 9, 8], [8, 11, 13, 10], [9, 12, 10, 11]]
theorem j11_44555_k10_dec : IsDecomp (edges .s3 11) j11_44555_k10 := isDecomp_strip (by decide +kernel)
theorem j11_44555_k10_side : KPrefix 10 (j11_44555_k10.headD []) := by decide +kernel

/-- V Table 3: `J8 → 42, 5, 11∗`. -/
def j8_445_k11s : List (List ℕ) := [[0, 1, 2, 5, 8, 10, 7, 9, 6, 4, 3], [1, 4, 7, 6, 3], [2, 3, 5, 4], [5, 6, 8, 7]]
theorem j8_445_k11s_dec : IsDecomp (edges .s3 8) j8_445_k11s := isDecomp_strip (by decide +kernel)
theorem j8_445_k11s_side : Star 8 11 (j8_445_k11s.headD []) := by decide +kernel

/-- V Table 3: `J8 → 3, 52, 11∗`. -/
def j8_355_k11s : List (List ℕ) := [[0, 1, 4, 2, 5, 8, 10, 7, 9, 6, 3], [1, 2, 3], [3, 4, 6, 7, 5], [4, 5, 6, 8, 7]]
theorem j8_355_k11s_dec : IsDecomp (edges .s3 8) j8_355_k11s := isDecomp_strip (by decide +kernel)
theorem j8_355_k11s_side : Star 8 11 (j8_355_k11s.headD []) := by decide +kernel

/-- V Table 3: `J8 → 33, 4, 11∗`. -/
def j8_3334_k11s : List (List ℕ) := [[0, 1, 4, 2, 5, 8, 10, 7, 9, 6, 3], [1, 2, 3], [3, 4, 5], [4, 7, 5, 6], [6, 7, 8]]
theorem j8_3334_k11s_dec : IsDecomp (edges .s3 8) j8_3334_k11s := isDecomp_strip (by decide +kernel)
theorem j8_3334_k11s_side : Star 8 11 (j8_3334_k11s.headD []) := by decide +kernel

/-- V Table 3: `J9 → 44, 11∗`. -/
def j9_4444_k11s : List (List ℕ) := [[1, 2, 4, 6, 9, 11, 8, 10, 7, 5, 3], [0, 1, 4, 3], [2, 3, 6, 5], [4, 5, 8, 7], [6, 7, 9, 8]]
theorem j9_4444_k11s_dec : IsDecomp (edges .s3 9) j9_4444_k11s := isDecomp_strip (by decide +kernel)
theorem j9_4444_k11s_side : Star 9 11 (j9_4444_k11s.headD []) := by decide +kernel

/-- V Table 3: `J10 → 4, 53, 11∗`. -/
def j10_4555_k11s : List (List ℕ) := [[2, 3, 6, 4, 7, 10, 12, 9, 11, 8, 5], [0, 1, 2, 4, 3], [1, 4, 5, 3], [5, 6, 9, 8, 7], [6, 7, 9, 10, 8]]
theorem j10_4555_k11s_dec : IsDecomp (edges .s3 10) j10_4555_k11s := isDecomp_strip (by decide +kernel)
theorem j10_4555_k11s_side : Star 10 11 (j10_4555_k11s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 55, 11∗`. -/
def j12_55555_k11s : List (List ℕ) := [[4, 5, 8, 6, 9, 12, 14, 11, 13, 10, 7], [0, 1, 2, 4, 3], [1, 4, 6, 5, 3], [2, 3, 6, 7, 5], [7, 8, 10, 11, 9], [8, 9, 10, 12, 11]]
theorem j12_55555_k11s_dec : IsDecomp (edges .s3 12) j12_55555_k11s := isDecomp_strip (by decide +kernel)
theorem j12_55555_k11s_side : Star 12 11 (j12_55555_k11s.headD []) := by decide +kernel

/-- V Table 3: `J9 → 53, 12∗`. -/
def j9_555_k12s : List (List ℕ) := [[0, 1, 2, 4, 6, 9, 11, 8, 10, 7, 5, 3], [1, 4, 5, 2, 3], [3, 4, 7, 8, 6], [5, 6, 7, 9, 8]]
theorem j9_555_k12s_dec : IsDecomp (edges .s3 9) j9_555_k12s := isDecomp_strip (by decide +kernel)
theorem j9_555_k12s_side : Star 9 12 (j9_555_k12s.headD []) := by decide +kernel

/-- V Table 3: `J9 → 3, 43, 12∗`. -/
def j9_3444_k12s : List (List ℕ) := [[0, 1, 4, 7, 10, 8, 11, 9, 6, 5, 2, 3], [1, 2, 4, 3], [3, 6, 4, 5], [5, 8, 6, 7], [7, 8, 9]]
theorem j9_3444_k12s_dec : IsDecomp (edges .s3 9) j9_3444_k12s := isDecomp_strip (by decide +kernel)
theorem j9_3444_k12s_side : Star 9 12 (j9_3444_k12s.headD []) := by decide +kernel

/-- V Table 3: `J9 → 32, 4, 5, 12∗`. -/
def j9_3345_k12s : List (List ℕ) := [[0, 1, 4, 7, 10, 8, 11, 9, 6, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 6], [5, 8, 6, 7], [7, 8, 9]]
theorem j9_3345_k12s_dec : IsDecomp (edges .s3 9) j9_3345_k12s := isDecomp_strip (by decide +kernel)
theorem j9_3345_k12s_side : Star 9 12 (j9_3345_k12s.headD []) := by decide +kernel

/-- V Table 3: `J9 → 35, 12∗`. -/
def j9_33333_k12s : List (List ℕ) := [[0, 1, 2, 4, 5, 7, 10, 8, 11, 9, 6, 3], [2, 3, 5], [1, 4, 3], [5, 6, 8], [4, 7, 6], [7, 8, 9]]
theorem j9_33333_k12s_dec : IsDecomp (edges .s3 9) j9_33333_k12s := isDecomp_strip (by decide +kernel)
theorem j9_33333_k12s_side : Star 9 12 (j9_33333_k12s.headD []) := by decide +kernel

/-- V Table 3: `J10 → 42, 52, 12∗`. -/
def j10_4455_k12s : List (List ℕ) := [[1, 2, 5, 8, 11, 9, 12, 10, 7, 4, 6, 3], [0, 1, 4, 3], [2, 3, 5, 4], [5, 6, 8, 9, 7], [6, 7, 8, 10, 9]]
theorem j10_4455_k12s_dec : IsDecomp (edges .s3 10) j10_4455_k12s := isDecomp_strip (by decide +kernel)
theorem j10_4455_k12s_side : Star 10 12 (j10_4455_k12s.headD []) := by decide +kernel

/-- V Table 3: `J11 → 44, 5, 12∗`. -/
def j11_44445_k12s : List (List ℕ) := [[2, 3, 6, 8, 11, 13, 10, 12, 9, 7, 5, 4], [0, 1, 4, 3], [1, 2, 5, 3], [4, 7, 8, 5, 6], [6, 7, 10, 9], [8, 9, 11, 10]]
theorem j11_44445_k12s_dec : IsDecomp (edges .s3 11) j11_44445_k12s := isDecomp_strip (by decide +kernel)
theorem j11_44445_k12s_side : Star 11 12 (j11_44445_k12s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 46, 12∗`. -/
def j12_444444_k12s : List (List ℕ) := [[3, 4, 7, 5, 8, 10, 13, 11, 14, 12, 9, 6], [0, 1, 2, 3], [1, 4, 5, 3], [2, 5, 6, 4], [6, 7, 9, 8], [7, 8, 11, 10], [9, 10, 12, 11]]
theorem j12_444444_k12s_dec : IsDecomp (edges .s3 12) j12_444444_k12s := isDecomp_strip (by decide +kernel)
theorem j12_444444_k12s_side : Star 12 12 (j12_444444_k12s.headD []) := by decide +kernel

/-- V Table 3: `J10 → 43, 5, 13∗`. -/
def j10_4445_k13s : List (List ℕ) := [[0, 1, 4, 6, 8, 11, 9, 12, 10, 7, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 7, 6], [5, 6, 9, 8], [7, 8, 10, 9]]
theorem j10_4445_k13s_dec : IsDecomp (edges .s3 10) j10_4445_k13s := isDecomp_strip (by decide +kernel)
theorem j10_4445_k13s_side : Star 10 13 (j10_4445_k13s.headD []) := by decide +kernel

/-- V Table 3: `J10 → 3, 4, 52, 13∗`. -/
def j10_3455_k13s : List (List ℕ) := [[0, 1, 2, 5, 8, 11, 9, 12, 10, 7, 4, 6, 3], [1, 4, 2, 3], [3, 4, 5], [5, 6, 8, 9, 7], [6, 7, 8, 10, 9]]
theorem j10_3455_k13s_dec : IsDecomp (edges .s3 10) j10_3455_k13s := isDecomp_strip (by decide +kernel)
theorem j10_3455_k13s_side : Star 10 13 (j10_3455_k13s.headD []) := by decide +kernel

/-- V Table 3: `J10 → 33, 42, 13∗`. -/
def j10_33344_k13s : List (List ℕ) := [[0, 1, 2, 5, 8, 11, 9, 12, 10, 7, 4, 6, 3], [1, 4, 2, 3], [3, 4, 5], [5, 6, 7], [6, 9, 7, 8], [8, 9, 10]]
theorem j10_33344_k13s_dec : IsDecomp (edges .s3 10) j10_33344_k13s := isDecomp_strip (by decide +kernel)
theorem j10_33344_k13s_side : Star 10 13 (j10_33344_k13s.headD []) := by decide +kernel

/-- V Table 3: `J10 → 34, 5, 13∗`. -/
def j10_33335_k13s : List (List ℕ) := [[0, 1, 2, 4, 7, 10, 12, 9, 11, 8, 5, 6, 3], [1, 4, 3], [2, 3, 5], [4, 5, 7, 9, 6], [6, 7, 8], [8, 9, 10]]
theorem j10_33335_k13s_dec : IsDecomp (edges .s3 10) j10_33335_k13s := isDecomp_strip (by decide +kernel)
theorem j10_33335_k13s_side : Star 10 13 (j10_33335_k13s.headD []) := by decide +kernel

/-- V Table 3: `J11 → 54, 13∗`. -/
def j11_5555_k13s : List (List ℕ) := [[1, 2, 4, 7, 5, 8, 11, 13, 10, 12, 9, 6, 3], [0, 1, 4, 5, 3], [2, 3, 4, 6, 5], [6, 7, 9, 10, 8], [7, 8, 9, 11, 10]]
theorem j11_5555_k13s_dec : IsDecomp (edges .s3 11) j11_5555_k13s := isDecomp_strip (by decide +kernel)
theorem j11_5555_k13s_side : Star 11 13 (j11_5555_k13s.headD []) := by decide +kernel

/-- V Table 3: `J11 → 45, 13∗`. -/
def j11_44444_k13s : List (List ℕ) := [[1, 4, 2, 5, 7, 9, 12, 10, 13, 11, 8, 6, 3], [0, 1, 2, 3], [3, 4, 6, 5], [4, 5, 8, 7], [6, 7, 10, 9], [8, 9, 11, 10]]
theorem j11_44444_k13s_dec : IsDecomp (edges .s3 11) j11_44444_k13s := isDecomp_strip (by decide +kernel)
theorem j11_44444_k13s_side : Star 11 13 (j11_44444_k13s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 42, 53, 13∗`. -/
def j12_44555_k13s : List (List ℕ) := [[2, 3, 5, 8, 6, 9, 12, 14, 11, 13, 10, 7, 4], [1, 2, 5, 6, 3], [0, 1, 4, 3], [4, 5, 7, 6], [7, 8, 10, 11, 9], [8, 9, 10, 12, 11]]
theorem j12_44555_k13s_dec : IsDecomp (edges .s3 12) j12_44555_k13s := isDecomp_strip (by decide +kernel)
theorem j12_44555_k13s_side : Star 12 13 (j12_44555_k13s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 43, 52, 14∗`. -/
def j12_44455_k14s : List (List ℕ) := [[1, 2, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 3], [0, 1, 4, 3], [2, 3, 6, 5], [4, 5, 7, 6], [7, 8, 10, 11, 9], [8, 9, 10, 12, 11]]
theorem j12_44455_k14s_dec : IsDecomp (edges .s3 12) j12_44455_k14s := isDecomp_strip (by decide +kernel)
theorem j12_44455_k14s_side : Star 12 14 (j12_44455_k14s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 3, 4, 53, 14∗`. -/
def j12_34555_k14s : List (List ℕ) := [[1, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 2, 3], [0, 1, 2, 4, 3], [3, 6, 4, 5], [5, 6, 7], [7, 8, 10, 11, 9], [8, 9, 10, 12, 11]]
theorem j12_34555_k14s_dec : IsDecomp (edges .s3 12) j12_34555_k14s := isDecomp_strip (by decide +kernel)
theorem j12_34555_k14s_side : Star 12 14 (j12_34555_k14s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 32, 44, 14∗`. -/
def j12_334444_k14s : List (List ℕ) := [[1, 2, 3, 6, 5, 8, 9, 12, 14, 11, 13, 10, 7, 4], [0, 1, 3], [2, 5, 3, 4], [4, 5, 7, 6], [7, 8, 10, 9], [6, 9, 11, 8], [10, 11, 12]]
theorem j12_334444_k14s_dec : IsDecomp (edges .s3 12) j12_334444_k14s := isDecomp_strip (by decide +kernel)
theorem j12_334444_k14s_side : Star 12 14 (j12_334444_k14s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 33, 42, 5, 14∗`. -/
def j12_333445_k14s : List (List ℕ) := [[1, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 2, 3], [0, 1, 2, 4, 3], [3, 6, 4, 5], [5, 6, 7], [7, 8, 9], [8, 11, 9, 10], [10, 11, 12]]
theorem j12_333445_k14s_dec : IsDecomp (edges .s3 12) j12_333445_k14s := isDecomp_strip (by decide +kernel)
theorem j12_333445_k14s_side : Star 12 14 (j12_333445_k14s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 34, 52, 14∗`. -/
def j12_333355_k14s : List (List ℕ) := [[1, 2, 3, 5, 8, 6, 9, 12, 14, 11, 13, 10, 7, 4], [0, 1, 3], [3, 4, 6], [2, 5, 4], [5, 6, 7], [7, 8, 11, 10, 9], [8, 9, 11, 12, 10]]
theorem j12_333355_k14s_dec : IsDecomp (edges .s3 12) j12_333355_k14s := isDecomp_strip (by decide +kernel)
theorem j12_333355_k14s_side : Star 12 14 (j12_333355_k14s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 36, 4, 14∗`. -/
def j12_3333334_k14s : List (List ℕ) := [[1, 2, 3, 5, 8, 6, 9, 12, 14, 11, 13, 10, 7, 4], [0, 1, 3], [2, 5, 4], [3, 4, 6], [5, 6, 7], [7, 8, 10, 9], [8, 9, 11], [10, 11, 12]]
theorem j12_3333334_k14s_dec : IsDecomp (edges .s3 12) j12_3333334_k14s := isDecomp_strip (by decide +kernel)
theorem j12_3333334_k14s_side : Star 12 14 (j12_3333334_k14s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 55, 14∗`. -/
def j13_55555_k14s : List (List ℕ) := [[2, 3, 6, 8, 10, 13, 15, 12, 14, 11, 9, 7, 4, 5], [0, 1, 2, 4, 3], [1, 4, 6, 5, 3], [5, 8, 9, 6, 7], [7, 8, 11, 12, 10], [9, 10, 11, 13, 12]]
theorem j13_55555_k14s_dec : IsDecomp (edges .s3 13) j13_55555_k14s := isDecomp_strip (by decide +kernel)
theorem j13_55555_k14s_side : Star 13 14 (j13_55555_k14s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 45, 5, 14∗`. -/
def j13_444445_k14s : List (List ℕ) := [[2, 5, 8, 10, 13, 15, 12, 14, 11, 9, 7, 6, 3, 4], [1, 4, 5, 3], [0, 1, 2, 3], [6, 9, 10, 7, 8], [4, 7, 5, 6], [8, 9, 12, 11], [10, 11, 13, 12]]
theorem j13_444445_k14s_dec : IsDecomp (edges .s3 13) j13_444445_k14s := isDecomp_strip (by decide +kernel)
theorem j13_444445_k14s_side : Star 13 14 (j13_444445_k14s.headD []) := by decide +kernel

/-- V Table 3: `J14 → 42, 54, 14∗`. -/
def j14_445555_k14s : List (List ℕ) := [[3, 4, 5, 7, 10, 8, 11, 14, 16, 13, 15, 12, 9, 6], [0, 1, 4, 2, 3], [1, 2, 5, 3], [4, 7, 8, 5, 6], [6, 7, 9, 8], [9, 10, 12, 13, 11], [10, 11, 12, 14, 13]]
theorem j14_445555_k14s_dec : IsDecomp (edges .s3 14) j14_445555_k14s := isDecomp_strip (by decide +kernel)
theorem j14_445555_k14s_side : Star 14 14 (j14_445555_k14s.headD []) := by decide +kernel

/-- V Table 3: `J14 → 47, 14∗`. -/
def j14_4444444_k14s : List (List ℕ) := [[3, 4, 7, 5, 8, 10, 12, 15, 13, 16, 14, 11, 9, 6], [0, 1, 2, 3], [1, 4, 5, 3], [2, 5, 6, 4], [6, 7, 9, 8], [7, 8, 11, 10], [9, 10, 13, 12], [11, 12, 14, 13]]
theorem j14_4444444_k14s_dec : IsDecomp (edges .s3 14) j14_4444444_k14s := isDecomp_strip (by decide +kernel)
theorem j14_4444444_k14s_side : Star 14 14 (j14_4444444_k14s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 44, 5, 15∗`. -/
def j12_44445_k15s : List (List ℕ) := [[0, 1, 4, 7, 9, 12, 14, 11, 13, 10, 8, 6, 5, 2, 3], [1, 2, 4, 3], [5, 8, 9, 6, 7], [3, 6, 4, 5], [7, 8, 11, 10], [9, 10, 12, 11]]
theorem j12_44445_k15s_dec : IsDecomp (edges .s3 12) j12_44445_k15s := isDecomp_strip (by decide +kernel)
theorem j12_44445_k15s_side : Star 12 15 (j12_44445_k15s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 3, 42, 52, 15∗`. -/
def j12_34455_k15s : List (List ℕ) := [[0, 1, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 2, 3], [1, 2, 4, 3], [3, 6, 7, 5], [4, 5, 6], [7, 8, 10, 11, 9], [8, 9, 10, 12, 11]]
theorem j12_34455_k15s_dec : IsDecomp (edges .s3 12) j12_34455_k15s := isDecomp_strip (by decide +kernel)
theorem j12_34455_k15s_side : Star 12 15 (j12_34455_k15s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 32, 53, 15∗`. -/
def j12_33555_k15s : List (List ℕ) := [[0, 1, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 6], [5, 6, 7], [7, 8, 10, 11, 9], [8, 9, 10, 12, 11]]
theorem j12_33555_k15s_dec : IsDecomp (edges .s3 12) j12_33555_k15s := isDecomp_strip (by decide +kernel)
theorem j12_33555_k15s_side : Star 12 15 (j12_33555_k15s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 33, 43, 15∗`. -/
def j12_333444_k15s : List (List ℕ) := [[0, 1, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 2, 3], [1, 2, 4, 3], [3, 6, 4, 5], [5, 6, 7], [7, 8, 9], [8, 11, 9, 10], [10, 11, 12]]
theorem j12_333444_k15s_dec : IsDecomp (edges .s3 12) j12_333444_k15s := isDecomp_strip (by decide +kernel)
theorem j12_333444_k15s_side : Star 12 15 (j12_333444_k15s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 34, 4, 5, 15∗`. -/
def j12_333345_k15s : List (List ℕ) := [[0, 1, 4, 7, 10, 13, 11, 14, 12, 9, 6, 8, 5, 2, 3], [1, 2, 4, 5, 3], [3, 4, 6], [5, 6, 7], [7, 8, 9], [8, 11, 9, 10], [10, 11, 12]]
theorem j12_333345_k15s_dec : IsDecomp (edges .s3 12) j12_333345_k15s := isDecomp_strip (by decide +kernel)
theorem j12_333345_k15s_side : Star 12 15 (j12_333345_k15s.headD []) := by decide +kernel

/-- V Table 3: `J12 → 37, 15∗`. -/
def j12_3333333_k15s : List (List ℕ) := [[0, 1, 2, 4, 5, 7, 8, 10, 13, 11, 14, 12, 9, 6, 3], [1, 4, 3], [2, 3, 5], [4, 7, 6], [5, 6, 8], [8, 9, 11], [7, 10, 9], [10, 11, 12]]
theorem j12_3333333_k15s_dec : IsDecomp (edges .s3 12) j12_3333333_k15s := isDecomp_strip (by decide +kernel)
theorem j12_3333333_k15s_side : Star 12 15 (j12_3333333_k15s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 4, 54, 15∗`. -/
def j13_45555_k15s : List (List ℕ) := [[1, 2, 5, 8, 11, 14, 12, 15, 13, 10, 7, 9, 6, 4, 3], [0, 1, 4, 2, 3], [3, 6, 8, 7, 5], [4, 5, 6, 7], [8, 9, 11, 12, 10], [9, 10, 11, 13, 12]]
theorem j13_45555_k15s_dec : IsDecomp (edges .s3 13) j13_45555_k15s := isDecomp_strip (by decide +kernel)
theorem j13_45555_k15s_side : Star 13 15 (j13_45555_k15s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 46, 15∗`. -/
def j13_444444_k15s : List (List ℕ) := [[1, 2, 5, 8, 10, 13, 15, 12, 14, 11, 9, 7, 4, 6, 3], [0, 1, 4, 3], [2, 3, 5, 4], [5, 6, 8, 7], [6, 7, 10, 9], [8, 9, 12, 11], [10, 11, 13, 12]]
theorem j13_444444_k15s_dec : IsDecomp (edges .s3 13) j13_444444_k15s := isDecomp_strip (by decide +kernel)
theorem j13_444444_k15s_side : Star 13 15 (j13_444444_k15s.headD []) := by decide +kernel

/-- V Table 3: `J14 → 43, 53, 15∗`. -/
def j14_444555_k15s : List (List ℕ) := [[2, 3, 6, 9, 12, 15, 13, 16, 14, 11, 8, 10, 7, 5, 4], [0, 1, 4, 3], [1, 2, 5, 3], [4, 7, 8, 5, 6], [6, 7, 9, 8], [9, 10, 12, 13, 11], [10, 11, 12, 14, 13]]
theorem j14_444555_k15s_dec : IsDecomp (edges .s3 14) j14_444555_k15s := isDecomp_strip (by decide +kernel)
theorem j14_444555_k15s_side : Star 14 15 (j14_444555_k15s.headD []) := by decide +kernel

/-- V Table 3: `J15 → 56, 15∗`. -/
def j15_555555_k15s : List (List ℕ) := [[3, 6, 4, 7, 10, 13, 16, 14, 17, 15, 12, 9, 11, 8, 5], [1, 4, 5, 2, 3], [0, 1, 2, 4, 3], [5, 6, 8, 9, 7], [6, 7, 8, 10, 9], [10, 11, 13, 14, 12], [11, 12, 13, 15, 14]]
theorem j15_555555_k15s_dec : IsDecomp (edges .s3 15) j15_555555_k15s := isDecomp_strip (by decide +kernel)
theorem j15_555555_k15s_side : Star 15 15 (j15_555555_k15s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 42, 53, 16∗`. -/
def j13_44555_k16s : List (List ℕ) := [[0, 1, 2, 5, 8, 11, 14, 12, 15, 13, 10, 7, 9, 6, 4, 3], [1, 4, 2, 3], [3, 6, 8, 7, 5], [4, 5, 6, 7], [8, 9, 11, 12, 10], [9, 10, 11, 13, 12]]
theorem j13_44555_k16s_dec : IsDecomp (edges .s3 13) j13_44555_k16s := isDecomp_strip (by decide +kernel)
theorem j13_44555_k16s_side : Star 13 16 (j13_44555_k16s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 3, 54, 16∗`. -/
def j13_35555_k16s : List (List ℕ) := [[0, 1, 2, 5, 8, 11, 14, 12, 15, 13, 10, 7, 9, 6, 4, 3], [2, 3, 5, 7, 4], [1, 4, 5, 6, 3], [6, 7, 8], [8, 9, 11, 12, 10], [9, 10, 11, 13, 12]]
theorem j13_35555_k16s_dec : IsDecomp (edges .s3 13) j13_35555_k16s := isDecomp_strip (by decide +kernel)
theorem j13_35555_k16s_side : Star 13 16 (j13_35555_k16s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 3, 45, 16∗`. -/
def j13_344444_k16s : List (List ℕ) := [[0, 1, 2, 5, 8, 11, 14, 12, 15, 13, 10, 9, 6, 7, 4, 3], [2, 3, 5, 4], [1, 4, 6, 3], [5, 6, 8, 7], [8, 9, 11, 10], [7, 10, 12, 9], [11, 12, 13]]
theorem j13_344444_k16s_dec : IsDecomp (edges .s3 13) j13_344444_k16s := isDecomp_strip (by decide +kernel)
theorem j13_344444_k16s_side : Star 13 16 (j13_344444_k16s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 32, 43, 5, 16∗`. -/
def j13_334445_k16s : List (List ℕ) := [[0, 1, 2, 5, 8, 11, 14, 12, 15, 13, 10, 9, 7, 4, 6, 3], [1, 4, 2, 3], [3, 4, 5], [5, 6, 8, 10, 7], [6, 7, 8, 9], [9, 12, 13, 11], [10, 11, 12]]
theorem j13_334445_k16s_dec : IsDecomp (edges .s3 13) j13_334445_k16s := isDecomp_strip (by decide +kernel)
theorem j13_334445_k16s_side : Star 13 16 (j13_334445_k16s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 33, 4, 52, 16∗`. -/
def j13_333455_k16s : List (List ℕ) := [[0, 1, 2, 5, 8, 11, 14, 12, 15, 13, 10, 9, 7, 4, 6, 3], [1, 4, 2, 3], [3, 4, 5], [5, 6, 7], [6, 9, 11, 10, 8], [7, 8, 9, 12, 10], [11, 12, 13]]
theorem j13_333455_k16s_dec : IsDecomp (edges .s3 13) j13_333455_k16s := isDecomp_strip (by decide +kernel)
theorem j13_333455_k16s_side : Star 13 16 (j13_333455_k16s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 35, 42, 16∗`. -/
def j13_3333344_k16s : List (List ℕ) := [[0, 1, 2, 5, 8, 11, 14, 12, 15, 13, 10, 9, 7, 4, 6, 3], [1, 4, 2, 3], [3, 4, 5], [5, 6, 7], [6, 9, 8], [7, 8, 10], [9, 12, 10, 11], [11, 12, 13]]
theorem j13_3333344_k16s_dec : IsDecomp (edges .s3 13) j13_3333344_k16s := isDecomp_strip (by decide +kernel)
theorem j13_3333344_k16s_side : Star 13 16 (j13_3333344_k16s.headD []) := by decide +kernel

/-- V Table 3: `J13 → 36, 5, 16∗`. -/
def j13_3333335_k16s : List (List ℕ) := [[0, 1, 4, 2, 5, 7, 10, 13, 15, 12, 14, 11, 8, 9, 6, 3], [1, 2, 3], [3, 4, 5], [5, 6, 8], [4, 7, 6], [7, 8, 10, 12, 9], [9, 10, 11], [11, 12, 13]]
theorem j13_3333335_k16s_dec : IsDecomp (edges .s3 13) j13_3333335_k16s := isDecomp_strip (by decide +kernel)
theorem j13_3333335_k16s_side : Star 13 16 (j13_3333335_k16s.headD []) := by decide +kernel

/-- V Table 3: `J14 → 44, 52, 16∗`. -/
def j14_444455_k16s : List (List ℕ) := [[1, 4, 2, 5, 7, 10, 8, 11, 14, 16, 13, 15, 12, 9, 6, 3], [0, 1, 2, 3], [3, 4, 6, 5], [4, 5, 8, 7], [6, 7, 9, 8], [9, 10, 12, 13, 11], [10, 11, 12, 14, 13]]
theorem j14_444455_k16s_dec : IsDecomp (edges .s3 14) j14_444455_k16s := isDecomp_strip (by decide +kernel)
theorem j14_444455_k16s_side : Star 14 16 (j14_444455_k16s.headD []) := by decide +kernel

/-- V Table 3: `J15 → 4, 55, 16∗`. -/
def j15_455555_k16s : List (List ℕ) := [[2, 3, 5, 6, 8, 11, 9, 12, 15, 17, 14, 16, 13, 10, 7, 4], [1, 2, 5, 4, 3], [0, 1, 4, 6, 3], [6, 7, 8, 10, 9], [5, 8, 9, 7], [10, 11, 13, 14, 12], [11, 12, 13, 15, 14]]
theorem j15_455555_k16s_dec : IsDecomp (edges .s3 15) j15_455555_k16s := isDecomp_strip (by decide +kernel)
theorem j15_455555_k16s_side : Star 15 16 (j15_455555_k16s.headD []) := by decide +kernel

/-- V Table 3: `J15 → 46, 5, 16∗`. -/
def j15_4444445_k16s : List (List ℕ) := [[2, 5, 8, 10, 12, 15, 17, 14, 16, 13, 11, 9, 7, 6, 3, 4], [1, 4, 5, 3], [0, 1, 2, 3], [6, 9, 12, 11, 8], [4, 7, 5, 6], [7, 8, 9, 10], [10, 11, 14, 13], [12, 13, 15, 14]]
theorem j15_4444445_k16s_dec : IsDecomp (edges .s3 15) j15_4444445_k16s := isDecomp_strip (by decide +kernel)
theorem j15_4444445_k16s_side : Star 15 16 (j15_4444445_k16s.headD []) := by decide +kernel

/-- V Table 3: `J16 → 48, 16∗`. -/
def j16_44444444_k16s : List (List ℕ) := [[3, 4, 7, 5, 8, 10, 12, 14, 17, 15, 18, 16, 13, 11, 9, 6], [0, 1, 2, 3], [1, 4, 5, 3], [2, 5, 6, 4], [6, 7, 9, 8], [7, 8, 11, 10], [9, 10, 13, 12], [11, 12, 15, 14], [13, 14, 16, 15]]
theorem j16_44444444_k16s_dec : IsDecomp (edges .s3 16) j16_44444444_k16s := isDecomp_strip (by decide +kernel)
theorem j16_44444444_k16s_side : Star 16 16 (j16_44444444_k16s.headD []) := by decide +kernel

/-- V Table 3: `J17 → 57, 16∗`. -/
def j17_5555555_k16s : List (List ℕ) := [[4, 5, 8, 6, 9, 12, 15, 18, 16, 19, 17, 14, 11, 13, 10, 7], [0, 1, 2, 4, 3], [1, 4, 6, 5, 3], [2, 3, 6, 7, 5], [7, 8, 10, 11, 9], [8, 9, 10, 12, 11], [12, 13, 15, 16, 14], [13, 14, 15, 17, 16]]
theorem j17_5555555_k16s_dec : IsDecomp (edges .s3 17) j17_5555555_k16s := isDecomp_strip (by decide +kernel)
theorem j17_5555555_k16s_side : Star 17 16 (j17_5555555_k16s.headD []) := by decide +kernel

/-- V Table 3: `J⁺3 → 42, 1+`. -/
def p3_44_l1 : List (List ℕ) := [[0, 1, 4, 2], [1, 2, 5, 3]]
def p3_44_l1_path : List ℕ := [0, 3, 2]
theorem p3_44_l1_dec : IsPlusDecomp [s(0, 2)] .s3 3 p3_44_l1 p3_44_l1_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p3_44_l1_side : PlusPath 1 p3_44_l1_path := by decide +kernel

/-- V Table 3: `J⁺4 → 4, 5, 3+`. -/
def p4_45_l3 : List (List ℕ) := [[0, 1, 3, 5, 2], [1, 2, 3, 4]]
def p4_45_l3_path : List ℕ := [0, 3, 6, 4, 2]
theorem p4_45_l3_dec : IsPlusDecomp [s(0, 2)] .s3 4 p4_45_l3 p4_45_l3_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p4_45_l3_side : PlusPath 3 p4_45_l3_path := by decide +kernel

/-- V Table 3: `J⁺4 → 52, 2+`. -/
def p4_55_l2 : List (List ℕ) := [[0, 1, 3, 5, 2], [1, 2, 3, 6, 4]]
def p4_55_l2_path : List ℕ := [0, 3, 4, 2]
theorem p4_55_l2_dec : IsPlusDecomp [s(0, 2)] .s3 4 p4_55_l2 p4_55_l2_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p4_55_l2_side : PlusPath 2 p4_55_l2_path := by decide +kernel

/-- V Table 3: `J⁺5 → 52, 5+∗`. -/
def p5_55_l5s : List (List ℕ) := [[0, 1, 4, 3, 2], [1, 2, 4, 5, 3]]
def p5_55_l5s_path : List ℕ := [0, 3, 6, 4, 7, 5, 2]
theorem p5_55_l5s_dec : IsPlusDecomp [s(0, 2)] .s3 5 p5_55_l5s p5_55_l5s_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p5_55_l5s_side : PlusStar 5 p5_55_l5s_path := by decide +kernel

/-- V Table 3: `J⁺6 → 34, 6+∗`. -/
def p6_3333_l6s : List (List ℕ) := [[0, 1, 2], [1, 3, 4], [2, 3, 5], [4, 5, 6]]
def p6_3333_l6s_path : List ℕ := [0, 3, 6, 8, 5, 7, 4, 2]
theorem p6_3333_l6s_dec : IsPlusDecomp [s(0, 2)] .s3 6 p6_3333_l6s p6_3333_l6s_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p6_3333_l6s_side : PlusStar 6 p6_3333_l6s_path := by decide +kernel

/-- V Table 3: `J⁺6 → 43, 6+∗`. -/
def p6_444_l6s : List (List ℕ) := [[0, 1, 3, 2], [1, 2, 5, 4], [3, 4, 6, 5]]
def p6_444_l6s_path : List ℕ := [0, 3, 6, 8, 5, 7, 4, 2]
theorem p6_444_l6s_dec : IsPlusDecomp [s(0, 2)] .s3 6 p6_444_l6s p6_444_l6s_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p6_444_l6s_side : PlusStar 6 p6_444_l6s_path := by decide +kernel

/-- V Table 3: `J⁺6 → 53, 3+`. -/
def p6_555_l3 : List (List ℕ) := [[0, 1, 4, 3, 2], [1, 2, 4, 5, 3], [4, 6, 8, 5, 7]]
def p6_555_l3_path : List ℕ := [0, 3, 6, 5, 2]
theorem p6_555_l3_dec : IsPlusDecomp [s(0, 2)] .s3 6 p6_555_l3 p6_555_l3_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p6_555_l3_side : PlusPath 3 p6_555_l3_path := by decide +kernel

/-- V Table 3: `J⁺7 → 53, 6+`. -/
def p7_555_l6 : List (List ℕ) := [[0, 1, 4, 3, 2], [1, 2, 5, 6, 3], [4, 5, 8, 6, 7]]
def p7_555_l6_path : List ℕ := [0, 3, 5, 7, 9, 6, 4, 2]
theorem p7_555_l6_dec : IsPlusDecomp [s(0, 2)] .s3 7 p7_555_l6 p7_555_l6_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p7_555_l6_side : PlusPath 6 p7_555_l6_path := by decide +kernel

/-- V Table 3: `J⁺8 → 54, 4+`. -/
def p8_5555_l4 : List (List ℕ) := [[0, 1, 3, 4, 2], [1, 2, 3, 5, 4], [4, 6, 5, 8, 7], [6, 8, 10, 7, 9]]
def p8_5555_l4_path : List ℕ := [0, 3, 6, 7, 5, 2]
theorem p8_5555_l4_dec : IsPlusDecomp [s(0, 2)] .s3 8 p8_5555_l4 p8_5555_l4_path :=
  isPlusDecomp_of_checkPlus (by decide +kernel)
theorem p8_5555_l4_side : PlusPath 4 p8_5555_l4_path := by decide +kernel

end Alspach.JFW.Sof3
