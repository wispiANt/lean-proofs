module

public import Alspach.SofSpliceM

@[expose] public section

/-!
# Strip S4: the `J_n` entries of V's appendix (generated from V's tables)

Every entry is kernel-checked (`checkCover`, SofCheck); the `k`-cycle is listed first
(picked by length and side condition). Side conditions: `KPrefix k` (Lemma 53 table),
`StarM` (Lemma 54 table). The last entries below are additional computer-found certificates, not in V.
-/

namespace Alspach.JFW.Sof4

open Alspach.JFW Alspach.JFW.SofM

/-- V Table 6: `J1 → 4`. -/
def j1_4 : List (List ℕ) := [[0, 4, 2, 3]]
theorem j1_4_dec : IsDecomp (edges .s4 1) j1_4 := isDecomp_strip (by decide +kernel)
theorem j1_4_len : j1_4.map List.length = [4] := rfl

/-- V Table 6: `J2 → 3, 5`. -/
def j2_35 : List (List ℕ) := [[0, 4, 1, 5, 3], [2, 3, 4]]
theorem j2_35_dec : IsDecomp (edges .s4 2) j2_35 := isDecomp_strip (by decide +kernel)
theorem j2_35_len : j2_35.map List.length = [5, 3] := rfl

/-- V Table 6: `J3 → 34`. -/
def j3_3333 : List (List ℕ) := [[0, 4, 3], [1, 5, 4], [2, 6, 4], [2, 5, 3]]
theorem j3_3333_dec : IsDecomp (edges .s4 3) j3_3333 := isDecomp_strip (by decide +kernel)
theorem j3_3333_len : j3_3333.map List.length = [3, 3, 3, 3] := rfl

/-- V Table 6: `J5 → 54`. -/
def j5_5555 : List (List ℕ) := [[0, 4, 2, 5, 3], [1, 5, 6, 3, 4], [2, 6, 4, 7, 3], [4, 8, 6, 7, 5]]
theorem j5_5555_dec : IsDecomp (edges .s4 5) j5_5555 := isDecomp_strip (by decide +kernel)
theorem j5_5555_len : j5_5555.map List.length = [5, 5, 5, 5] := rfl

/-- V Table 6: `J3 → 32, 6`. -/
def j3_33_k6 : List (List ℕ) := [[0, 4, 1, 5, 2, 3], [2, 6, 4], [3, 4, 5]]
theorem j3_33_k6_dec : IsDecomp (edges .s4 3) j3_33_k6 := isDecomp_strip (by decide +kernel)
theorem j3_33_k6_side : KPrefix 6 (j3_33_k6.headD []) := by decide +kernel

/-- V Table 6: `J4 → 52, 6`. -/
def j4_55_k6 : List (List ℕ) := [[0, 4, 1, 5, 2, 3], [2, 6, 5, 3, 4], [4, 5, 7, 3, 6]]
theorem j4_55_k6_dec : IsDecomp (edges .s4 4) j4_55_k6 := isDecomp_strip (by decide +kernel)
theorem j4_55_k6_side : KPrefix 6 (j4_55_k6.headD []) := by decide +kernel

/-- V Table 6: `J4 → 4, 5, 7`. -/
def j4_45_k7 : List (List ℕ) := [[0, 4, 1, 5, 2, 6, 3], [2, 3, 5, 6, 4], [3, 7, 5, 4]]
theorem j4_45_k7_dec : IsDecomp (edges .s4 4) j4_45_k7 := isDecomp_strip (by decide +kernel)
theorem j4_45_k7_side : KPrefix 7 (j4_45_k7.headD []) := by decide +kernel

/-- V Table 6: `J4 → 33, 7`. -/
def j4_333_k7 : List (List ℕ) := [[0, 4, 1, 5, 2, 6, 3], [2, 3, 4], [3, 7, 5], [4, 5, 6]]
theorem j4_333_k7_dec : IsDecomp (edges .s4 4) j4_333_k7 := isDecomp_strip (by decide +kernel)
theorem j4_333_k7_side : KPrefix 7 (j4_333_k7.headD []) := by decide +kernel

/-- V Table 6: `J5 → 43, 8`. -/
def j5_444_k8 : List (List ℕ) := [[0, 4, 1, 5, 2, 6, 7, 3], [2, 3, 6, 4], [3, 4, 7, 5], [4, 8, 6, 5]]
theorem j5_444_k8_dec : IsDecomp (edges .s4 5) j5_444_k8 := isDecomp_strip (by decide +kernel)
theorem j5_444_k8_side : KPrefix 8 (j5_444_k8.headD []) := by decide +kernel

/-- V Table 6: `J5 → 3, 4, 5, 8`. -/
def j5_345_k8 : List (List ℕ) := [[0, 4, 1, 5, 2, 6, 7, 3], [2, 3, 4], [3, 6, 8, 4, 5], [4, 7, 5, 6]]
theorem j5_345_k8_dec : IsDecomp (edges .s4 5) j5_345_k8 := isDecomp_strip (by decide +kernel)
theorem j5_345_k8_side : KPrefix 8 (j5_345_k8.headD []) := by decide +kernel

/-- V Table 6: `J5 → 34, 8`. -/
def j5_3333_k8 : List (List ℕ) := [[0, 4, 1, 5, 2, 6, 7, 3], [2, 3, 4], [3, 6, 5], [4, 8, 6], [4, 7, 5]]
theorem j5_3333_k8_dec : IsDecomp (edges .s4 5) j5_3333_k8 := isDecomp_strip (by decide +kernel)
theorem j5_3333_k8_side : KPrefix 8 (j5_3333_k8.headD []) := by decide +kernel

/-- V Table 6: `J6 → 32, 52, 8`. -/
def j6_3355_k8 : List (List ℕ) := [[0, 4, 1, 5, 2, 6, 7, 3], [2, 3, 4], [3, 6, 8, 4, 5], [4, 7, 9, 5, 6], [5, 8, 7]]
theorem j6_3355_k8_dec : IsDecomp (edges .s4 6) j6_3355_k8 := isDecomp_strip (by decide +kernel)
theorem j6_3355_k8_side : KPrefix 8 (j6_3355_k8.headD []) := by decide +kernel

/-- V Table 6: `J7 → 54, 8`. -/
def j7_5555_k8 : List (List ℕ) := [[0, 4, 1, 5, 2, 6, 7, 3], [2, 3, 5, 6, 4], [3, 6, 8, 5, 4], [5, 9, 8, 4, 7], [7, 8, 10, 6, 9]]
theorem j7_5555_k8_dec : IsDecomp (edges .s4 7) j7_5555_k8 := isDecomp_strip (by decide +kernel)
theorem j7_5555_k8_side : KPrefix 8 (j7_5555_k8.headD []) := by decide +kernel

/-- V Table 6: `J6 → 53, 9∗`. -/
def j6_555_k9s : List (List ℕ) := [[2, 6, 8, 4, 1, 5, 9, 7, 3], [0, 4, 2, 5, 3], [3, 6, 7, 5, 4], [4, 7, 8, 5, 6]]
theorem j6_555_k9s_dec : IsDecomp (edges .s4 6) j6_555_k9s := isDecomp_strip (by decide +kernel)
theorem j6_555_k9s_side : StarM .s4 6 9 (j6_555_k9s.headD []) := by decide +kernel

/-- V Table 6: `J6 → 3, 43, 9∗`. -/
def j6_3444_k9s : List (List ℕ) := [[2, 6, 8, 4, 1, 5, 9, 7, 3], [0, 4, 3], [2, 5, 6, 4], [3, 6, 7, 5], [4, 7, 8, 5]]
theorem j6_3444_k9s_dec : IsDecomp (edges .s4 6) j6_3444_k9s := isDecomp_strip (by decide +kernel)
theorem j6_3444_k9s_side : StarM .s4 6 9 (j6_3444_k9s.headD []) := by decide +kernel

/-- V Table 6: `J6 → 32, 4, 5, 9∗`. -/
def j6_3345_k9s : List (List ℕ) := [[2, 6, 8, 4, 1, 5, 9, 7, 3], [0, 4, 2, 5, 3], [3, 6, 4], [4, 7, 5], [5, 8, 7, 6]]
theorem j6_3345_k9s_dec : IsDecomp (edges .s4 6) j6_3345_k9s := isDecomp_strip (by decide +kernel)
theorem j6_3345_k9s_side : StarM .s4 6 9 (j6_3345_k9s.headD []) := by decide +kernel

/-- V Table 6: `J6 → 35, 9∗`. -/
def j6_33333_k9s : List (List ℕ) := [[2, 6, 8, 4, 1, 5, 9, 7, 3], [0, 4, 3], [2, 5, 4], [3, 6, 5], [4, 7, 6], [5, 8, 7]]
theorem j6_33333_k9s_dec : IsDecomp (edges .s4 6) j6_33333_k9s := isDecomp_strip (by decide +kernel)
theorem j6_33333_k9s_side : StarM .s4 6 9 (j6_33333_k9s.headD []) := by decide +kernel

/-- V Table 6: `J7 → 33, 52, 9∗`. -/
def j7_33355_k9s : List (List ℕ) := [[2, 3, 7, 9, 6, 10, 8, 5, 4], [0, 4, 1, 5, 3], [2, 6, 5], [3, 6, 4], [5, 9, 8, 4, 7], [6, 7, 8]]
theorem j7_33355_k9s_dec : IsDecomp (edges .s4 7) j7_33355_k9s := isDecomp_strip (by decide +kernel)
theorem j7_33355_k9s_side : StarM .s4 7 9 (j7_33355_k9s.headD []) := by decide +kernel

/-- V Table 6: `J7 → 42, 52, 10∗`. -/
def j7_4455_k10s : List (List ℕ) := [[2, 3, 7, 9, 6, 10, 8, 5, 1, 4], [0, 4, 6, 5, 3], [3, 6, 2, 5, 4], [4, 8, 6, 7], [5, 9, 8, 7]]
theorem j7_4455_k10s_dec : IsDecomp (edges .s4 7) j7_4455_k10s := isDecomp_strip (by decide +kernel)
theorem j7_4455_k10s_side : StarM .s4 7 10 (j7_4455_k10s.headD []) := by decide +kernel

/-- V Table 6: `J7 → 3, 53, 10∗`. -/
def j7_3555_k10s : List (List ℕ) := [[2, 3, 7, 9, 6, 10, 8, 5, 1, 4], [0, 4, 3], [2, 6, 4, 7, 5], [3, 6, 8, 4, 5], [5, 9, 8, 7, 6]]
theorem j7_3555_k10s_dec : IsDecomp (edges .s4 7) j7_3555_k10s := isDecomp_strip (by decide +kernel)
theorem j7_3555_k10s_side : StarM .s4 7 10 (j7_3555_k10s.headD []) := by decide +kernel

/-- V Table 6: `J7 → 32, 43, 10∗`. -/
def j7_33444_k10s : List (List ℕ) := [[2, 3, 7, 9, 6, 10, 8, 5, 1, 4], [0, 4, 3], [2, 6, 4, 5], [3, 6, 5], [4, 8, 6, 7], [5, 9, 8, 7]]
theorem j7_33444_k10s_dec : IsDecomp (edges .s4 7) j7_33444_k10s := isDecomp_strip (by decide +kernel)
theorem j7_33444_k10s_side : StarM .s4 7 10 (j7_33444_k10s.headD []) := by decide +kernel

/-- V Table 6: `J7 → 33, 4, 5, 10∗`. -/
def j7_33345_k10s : List (List ℕ) := [[2, 3, 7, 9, 6, 10, 8, 5, 1, 4], [0, 4, 3], [2, 6, 4, 7, 5], [3, 6, 5], [4, 8, 9, 5], [6, 7, 8]]
theorem j7_33345_k10s_dec : IsDecomp (edges .s4 7) j7_33345_k10s := isDecomp_strip (by decide +kernel)
theorem j7_33345_k10s_side : StarM .s4 7 10 (j7_33345_k10s.headD []) := by decide +kernel

/-- V Table 6: `J7 → 36, 10∗`. -/
def j7_333333_k10s : List (List ℕ) := [[2, 5, 1, 4, 8, 10, 6, 9, 7, 3], [0, 4, 3], [3, 6, 5], [4, 7, 5], [2, 6, 4], [5, 9, 8], [6, 7, 8]]
theorem j7_333333_k10s_dec : IsDecomp (edges .s4 7) j7_333333_k10s := isDecomp_strip (by decide +kernel)
theorem j7_333333_k10s_side : StarM .s4 7 10 (j7_333333_k10s.headD []) := by decide +kernel

/-- V Table 6: `J8 → 34, 52, 10∗`. -/
def j8_333355_k10s : List (List ℕ) := [[2, 3, 5, 6, 9, 11, 7, 10, 8, 4], [0, 4, 3], [1, 5, 2, 6, 4], [3, 7, 6], [4, 7, 5], [6, 10, 9, 5, 8], [7, 8, 9]]
theorem j8_333355_k10s_dec : IsDecomp (edges .s4 8) j8_333355_k10s := isDecomp_strip (by decide +kernel)
theorem j8_333355_k10s_side : StarM .s4 8 10 (j8_333355_k10s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 56, 10∗`. -/
def j10_555555_k10s : List (List ℕ) := [[4, 5, 7, 8, 11, 13, 9, 12, 10, 6], [0, 4, 2, 5, 3], [1, 5, 6, 3, 4], [2, 6, 9, 7, 3], [4, 8, 10, 11, 7], [5, 9, 11, 12, 8], [6, 7, 10, 9, 8]]
theorem j10_555555_k10s_dec : IsDecomp (edges .s4 10) j10_555555_k10s := isDecomp_strip (by decide +kernel)
theorem j10_555555_k10s_side : StarM .s4 10 10 (j10_555555_k10s.headD []) := by decide +kernel

/-- V Table 6: `J8 → 44, 5, 11∗`. -/
def j8_44445_k11s : List (List ℕ) := [[2, 6, 9, 11, 7, 10, 8, 4, 1, 5, 3], [0, 4, 6, 7, 3], [2, 5, 7, 4], [3, 6, 5, 4], [5, 9, 7, 8], [6, 10, 9, 8]]
theorem j8_44445_k11s_dec : IsDecomp (edges .s4 8) j8_44445_k11s := isDecomp_strip (by decide +kernel)
theorem j8_44445_k11s_side : StarM .s4 8 11 (j8_44445_k11s.headD []) := by decide +kernel

/-- V Table 6: `J8 → 3, 42, 52, 11∗`. -/
def j8_34455_k11s : List (List ℕ) := [[2, 6, 9, 11, 7, 10, 8, 4, 1, 5, 3], [0, 4, 3], [2, 5, 7, 6, 4], [4, 7, 3, 6, 5], [5, 9, 7, 8], [6, 10, 9, 8]]
theorem j8_34455_k11s_dec : IsDecomp (edges .s4 8) j8_34455_k11s := isDecomp_strip (by decide +kernel)
theorem j8_34455_k11s_side : StarM .s4 8 11 (j8_34455_k11s.headD []) := by decide +kernel

/-- V Table 6: `J8 → 32, 53, 11∗`. -/
def j8_33555_k11s : List (List ℕ) := [[2, 6, 9, 11, 7, 10, 8, 4, 1, 5, 3], [0, 4, 3], [2, 5, 4], [3, 7, 5, 8, 6], [4, 7, 9, 5, 6], [6, 10, 9, 8, 7]]
theorem j8_33555_k11s_dec : IsDecomp (edges .s4 8) j8_33555_k11s := isDecomp_strip (by decide +kernel)
theorem j8_33555_k11s_side : StarM .s4 8 11 (j8_33555_k11s.headD []) := by decide +kernel

/-- V Table 6: `J8 → 33, 43, 11∗`. -/
def j8_333444_k11s : List (List ℕ) := [[2, 6, 9, 11, 7, 10, 8, 4, 1, 5, 3], [0, 4, 3], [2, 5, 4], [3, 7, 5, 6], [4, 7, 6], [5, 9, 7, 8], [6, 10, 9, 8]]
theorem j8_333444_k11s_dec : IsDecomp (edges .s4 8) j8_333444_k11s := isDecomp_strip (by decide +kernel)
theorem j8_333444_k11s_side : StarM .s4 8 11 (j8_333444_k11s.headD []) := by decide +kernel

/-- V Table 6: `J8 → 34, 4, 5, 11∗`. -/
def j8_333345_k11s : List (List ℕ) := [[2, 6, 9, 11, 7, 10, 8, 4, 1, 5, 3], [0, 4, 3], [2, 5, 4], [3, 7, 5, 8, 6], [4, 7, 6], [5, 9, 10, 6], [7, 8, 9]]
theorem j8_333345_k11s_dec : IsDecomp (edges .s4 8) j8_333345_k11s := isDecomp_strip (by decide +kernel)
theorem j8_333345_k11s_side : StarM .s4 8 11 (j8_333345_k11s.headD []) := by decide +kernel

/-- V Table 6: `J8 → 37, 11∗`. -/
def j8_3333333_k11s : List (List ℕ) := [[2, 6, 10, 8, 4, 1, 5, 9, 11, 7, 3], [0, 4, 3], [3, 6, 5], [2, 5, 4], [6, 9, 8], [4, 7, 6], [5, 8, 7], [7, 10, 9]]
theorem j8_3333333_k11s_dec : IsDecomp (edges .s4 8) j8_3333333_k11s := isDecomp_strip (by decide +kernel)
theorem j8_3333333_k11s_side : StarM .s4 8 11 (j8_3333333_k11s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 55, 11∗`. -/
def j9_55555_k11s : List (List ℕ) := [[2, 3, 5, 9, 11, 8, 12, 10, 7, 6, 4], [0, 4, 5, 6, 3], [1, 5, 7, 3, 4], [2, 6, 9, 8, 5], [4, 8, 10, 9, 7], [6, 10, 11, 7, 8]]
theorem j9_55555_k11s_dec : IsDecomp (edges .s4 9) j9_55555_k11s := isDecomp_strip (by decide +kernel)
theorem j9_55555_k11s_side : StarM .s4 9 11 (j9_55555_k11s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 35, 52, 11∗`. -/
def j9_3333355_k11s : List (List ℕ) := [[2, 3, 5, 9, 11, 8, 12, 10, 7, 6, 4], [0, 4, 3], [1, 5, 4], [2, 6, 3, 7, 5], [4, 8, 7], [5, 8, 6], [7, 11, 10, 6, 9], [8, 9, 10]]
theorem j9_3333355_k11s_dec : IsDecomp (edges .s4 9) j9_3333355_k11s := isDecomp_strip (by decide +kernel)
theorem j9_3333355_k11s_side : StarM .s4 9 11 (j9_3333355_k11s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 4, 54, 12∗`. -/
def j9_45555_k12s : List (List ℕ) := [[2, 3, 6, 7, 10, 12, 8, 11, 9, 5, 1, 4], [0, 4, 6, 5, 3], [2, 6, 9, 7, 5], [3, 7, 8, 5, 4], [4, 8, 10, 11, 7], [6, 10, 9, 8]]
theorem j9_45555_k12s_dec : IsDecomp (edges .s4 9) j9_45555_k12s := isDecomp_strip (by decide +kernel)
theorem j9_45555_k12s_side : StarM .s4 9 12 (j9_45555_k12s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 46, 12∗`. -/
def j9_444444_k12s : List (List ℕ) := [[2, 3, 6, 7, 10, 12, 8, 11, 9, 5, 1, 4], [0, 4, 5, 3], [2, 6, 8, 5], [3, 7, 8, 4], [4, 7, 5, 6], [6, 10, 8, 9], [7, 11, 10, 9]]
theorem j9_444444_k12s_dec : IsDecomp (edges .s4 9) j9_444444_k12s := isDecomp_strip (by decide +kernel)
theorem j9_444444_k12s_side : StarM .s4 9 12 (j9_444444_k12s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 3, 44, 5, 12∗`. -/
def j9_344445_k12s : List (List ℕ) := [[2, 3, 6, 7, 10, 12, 8, 11, 9, 5, 1, 4], [0, 4, 3], [2, 6, 4, 7, 5], [3, 7, 8, 5], [4, 8, 6, 5], [6, 10, 8, 9], [7, 11, 10, 9]]
theorem j9_344445_k12s_dec : IsDecomp (edges .s4 9) j9_344445_k12s := isDecomp_strip (by decide +kernel)
theorem j9_344445_k12s_side : StarM .s4 9 12 (j9_344445_k12s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 32, 42, 52, 12∗`. -/
def j9_334455_k12s : List (List ℕ) := [[2, 3, 6, 7, 10, 12, 8, 11, 9, 5, 1, 4], [0, 4, 3], [2, 6, 4, 7, 5], [3, 7, 8, 4, 5], [5, 8, 6], [6, 10, 8, 9], [7, 11, 10, 9]]
theorem j9_334455_k12s_dec : IsDecomp (edges .s4 9) j9_334455_k12s := isDecomp_strip (by decide +kernel)
theorem j9_334455_k12s_side : StarM .s4 9 12 (j9_334455_k12s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 33, 53, 12∗`. -/
def j9_333555_k12s : List (List ℕ) := [[2, 3, 6, 7, 10, 12, 8, 11, 9, 5, 1, 4], [0, 4, 3], [2, 6, 4, 7, 5], [3, 7, 8, 4, 5], [5, 8, 6], [6, 10, 9], [7, 11, 10, 8, 9]]
theorem j9_333555_k12s_dec : IsDecomp (edges .s4 9) j9_333555_k12s := isDecomp_strip (by decide +kernel)
theorem j9_333555_k12s_side : StarM .s4 9 12 (j9_333555_k12s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 34, 43, 12∗`. -/
def j9_3333444_k12s : List (List ℕ) := [[2, 3, 6, 7, 10, 12, 8, 11, 9, 5, 1, 4], [0, 4, 3], [2, 6, 4, 5], [3, 7, 5], [4, 8, 7], [5, 8, 6], [6, 10, 8, 9], [7, 11, 10, 9]]
theorem j9_3333444_k12s_dec : IsDecomp (edges .s4 9) j9_3333444_k12s := isDecomp_strip (by decide +kernel)
theorem j9_3333444_k12s_side : StarM .s4 9 12 (j9_3333444_k12s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 35, 4, 5, 12∗`. -/
def j9_3333345_k12s : List (List ℕ) := [[2, 3, 6, 7, 10, 12, 8, 11, 9, 5, 1, 4], [0, 4, 3], [2, 6, 4, 5], [5, 8, 6], [3, 7, 5], [6, 10, 9], [4, 8, 10, 11, 7], [7, 8, 9]]
theorem j9_3333345_k12s_dec : IsDecomp (edges .s4 9) j9_3333345_k12s := isDecomp_strip (by decide +kernel)
theorem j9_3333345_k12s_side : StarM .s4 9 12 (j9_3333345_k12s.headD []) := by decide +kernel

/-- V Table 6: `J9 → 38, 12∗`. -/
def j9_33333333_k12s : List (List ℕ) := [[2, 3, 6, 10, 12, 8, 7, 11, 9, 5, 1, 4], [0, 4, 3], [4, 8, 5], [3, 7, 5], [2, 6, 5], [4, 7, 6], [7, 10, 9], [6, 9, 8], [8, 11, 10]]
theorem j9_33333333_k12s_dec : IsDecomp (edges .s4 9) j9_33333333_k12s := isDecomp_strip (by decide +kernel)
theorem j9_33333333_k12s_side : StarM .s4 9 12 (j9_33333333_k12s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 3, 55, 12∗`. -/
def j10_355555_k12s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 5, 3, 4], [0, 4, 6, 7, 3], [1, 5, 6, 8, 4], [2, 5, 9, 6, 3], [4, 7, 9, 8, 5], [8, 12, 11, 9, 10], [7, 11, 10]]
theorem j10_355555_k12s_dec : IsDecomp (edges .s4 10) j10_355555_k12s := isDecomp_strip (by decide +kernel)
theorem j10_355555_k12s_side : StarM .s4 10 12 (j10_355555_k12s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 36, 52, 12∗`. -/
def j10_33333355_k12s : List (List ℕ) := [[2, 6, 10, 12, 8, 9, 13, 11, 7, 5, 3, 4], [0, 4, 6, 7, 3], [1, 5, 4], [2, 5, 8, 6, 3], [5, 9, 6], [4, 8, 7], [8, 11, 10], [7, 10, 9], [9, 12, 11]]
theorem j10_33333355_k12s_dec : IsDecomp (edges .s4 10) j10_33333355_k12s := isDecomp_strip (by decide +kernel)
theorem j10_33333355_k12s_side : StarM .s4 10 12 (j10_33333355_k12s.headD []) := by decide +kernel

/-- V Table 6: `J13 → 58, 12∗`. -/
def j13_55555555_k12s : List (List ℕ) := [[5, 9, 13, 15, 12, 16, 14, 11, 10, 8, 6, 7], [0, 4, 2, 5, 3], [1, 5, 6, 3, 4], [2, 6, 9, 7, 3], [4, 8, 7, 10, 6], [4, 7, 11, 8, 5], [8, 12, 14, 10, 9], [9, 12, 10, 13, 11], [11, 15, 14, 13, 12]]
theorem j13_55555555_k12s_dec : IsDecomp (edges .s4 13) j13_55555555_k12s := isDecomp_strip (by decide +kernel)
theorem j13_55555555_k12s_side : StarM .s4 13 12 (j13_55555555_k12s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 43, 53, 13∗`. -/
def j10_444555_k13s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 3, 5, 1, 4], [0, 4, 5, 2, 3], [3, 6, 5, 7, 4], [4, 8, 5, 9, 6], [6, 7, 9, 8], [7, 11, 9, 10], [8, 12, 11, 10]]
theorem j10_444555_k13s_dec : IsDecomp (edges .s4 10) j10_444555_k13s := isDecomp_strip (by decide +kernel)
theorem j10_444555_k13s_side : StarM .s4 10 13 (j10_444555_k13s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 3, 4, 54, 13∗`. -/
def j10_345555_k13s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 3, 5, 1, 4], [0, 4, 5, 2, 3], [3, 6, 4], [5, 6, 8, 4, 7], [5, 9, 7, 10, 8], [6, 9, 11, 7], [8, 12, 11, 10, 9]]
theorem j10_345555_k13s_dec : IsDecomp (edges .s4 10) j10_345555_k13s := isDecomp_strip (by decide +kernel)
theorem j10_345555_k13s_side : StarM .s4 10 13 (j10_345555_k13s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 3, 46, 13∗`. -/
def j10_3444444_k13s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 3, 5, 1, 4], [0, 4, 3], [2, 5, 6, 3], [4, 8, 6, 7], [4, 5, 9, 6], [5, 8, 9, 7], [7, 11, 9, 10], [8, 12, 11, 10]]
theorem j10_3444444_k13s_dec : IsDecomp (edges .s4 10) j10_3444444_k13s := isDecomp_strip (by decide +kernel)
theorem j10_3444444_k13s_side : StarM .s4 10 13 (j10_3444444_k13s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 32, 44, 5, 13∗`. -/
def j10_3344445_k13s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 3, 5, 1, 4], [0, 4, 5, 2, 3], [3, 6, 4], [4, 8, 6, 7], [5, 9, 7], [5, 8, 9, 6], [7, 11, 9, 10], [8, 12, 11, 10]]
theorem j10_3344445_k13s_dec : IsDecomp (edges .s4 10) j10_3344445_k13s := isDecomp_strip (by decide +kernel)
theorem j10_3344445_k13s_side : StarM .s4 10 13 (j10_3344445_k13s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 33, 42, 52, 13∗`. -/
def j10_3334455_k13s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 3, 5, 1, 4], [0, 4, 5, 2, 3], [3, 6, 4], [5, 6, 8, 4, 7], [5, 9, 8], [6, 9, 7], [7, 11, 9, 10], [8, 12, 11, 10]]
theorem j10_3334455_k13s_dec : IsDecomp (edges .s4 10) j10_3334455_k13s := isDecomp_strip (by decide +kernel)
theorem j10_3334455_k13s_side : StarM .s4 10 13 (j10_3334455_k13s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 34, 53, 13∗`. -/
def j10_3333555_k13s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 3, 5, 1, 4], [0, 4, 5, 2, 3], [3, 6, 4], [5, 6, 8, 4, 7], [5, 9, 8], [6, 9, 7], [8, 12, 11, 7, 10], [9, 10, 11]]
theorem j10_3333555_k13s_dec : IsDecomp (edges .s4 10) j10_3333555_k13s := isDecomp_strip (by decide +kernel)
theorem j10_3333555_k13s_side : StarM .s4 10 13 (j10_3333555_k13s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 35, 43, 13∗`. -/
def j10_33333444_k13s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 3, 5, 1, 4], [0, 4, 3], [2, 5, 6, 3], [4, 8, 6], [4, 7, 5], [6, 9, 11, 7], [5, 9, 8], [7, 10, 9], [8, 12, 11, 10]]
theorem j10_33333444_k13s_dec : IsDecomp (edges .s4 10) j10_33333444_k13s := isDecomp_strip (by decide +kernel)
theorem j10_33333444_k13s_side : StarM .s4 10 13 (j10_33333444_k13s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 36, 4, 5, 13∗`. -/
def j10_33333345_k13s : List (List ℕ) := [[2, 6, 10, 12, 9, 13, 11, 8, 7, 3, 5, 1, 4], [0, 4, 3], [2, 5, 6, 3], [5, 9, 7], [4, 8, 5], [4, 7, 6], [8, 12, 11, 7, 10], [6, 9, 8], [9, 10, 11]]
theorem j10_33333345_k13s_dec : IsDecomp (edges .s4 10) j10_33333345_k13s := isDecomp_strip (by decide +kernel)
theorem j10_33333345_k13s_side : StarM .s4 10 13 (j10_33333345_k13s.headD []) := by decide +kernel

/-- V Table 6: `J10 → 39, 13∗`. -/
def j10_333333333_k13s : List (List ℕ) := [[2, 6, 10, 12, 8, 9, 13, 11, 7, 4, 1, 5, 3], [2, 5, 4], [0, 4, 3], [5, 9, 6], [3, 7, 6], [4, 8, 6], [5, 8, 7], [8, 11, 10], [7, 10, 9], [9, 12, 11]]
theorem j10_333333333_k13s_dec : IsDecomp (edges .s4 10) j10_333333333_k13s := isDecomp_strip (by decide +kernel)
theorem j10_333333333_k13s_side : StarM .s4 10 13 (j10_333333333_k13s.headD []) := by decide +kernel

/-- V Table 6: `J11 → 32, 55, 13∗`. -/
def j11_3355555_k13s : List (List ℕ) := [[2, 3, 7, 11, 13, 10, 14, 12, 9, 8, 5, 6, 4], [0, 4, 1, 5, 3], [3, 6, 2, 5, 4], [4, 8, 6, 9, 7], [5, 9, 10, 6, 7], [7, 10, 8], [8, 12, 11], [9, 13, 12, 10, 11]]
theorem j11_3355555_k13s_dec : IsDecomp (edges .s4 11) j11_3355555_k13s := isDecomp_strip (by decide +kernel)
theorem j11_3355555_k13s_side : StarM .s4 11 13 (j11_3355555_k13s.headD []) := by decide +kernel

/-- V Table 6: `J11 → 37, 52, 13∗`. -/
def j11_333333355_k13s : List (List ℕ) := [[2, 3, 7, 11, 13, 9, 10, 14, 12, 8, 5, 6, 4], [1, 5, 4], [2, 6, 9, 7, 5], [0, 4, 3], [3, 6, 8, 9, 5], [4, 8, 7], [9, 12, 11], [6, 10, 7], [8, 11, 10], [10, 13, 12]]
theorem j11_333333355_k13s_dec : IsDecomp (edges .s4 11) j11_333333355_k13s := isDecomp_strip (by decide +kernel)
theorem j11_333333355_k13s_side : StarM .s4 11 13 (j11_333333355_k13s.headD []) := by decide +kernel

/-- V Table 6: `J12 → 57, 13∗`. -/
def j12_5555555_k13s : List (List ℕ) := [[3, 4, 8, 12, 14, 11, 15, 13, 10, 9, 6, 7, 5], [0, 4, 2, 6, 3], [1, 5, 8, 6, 4], [2, 5, 4, 7, 3], [5, 9, 7, 10, 6], [7, 11, 13, 9, 8], [8, 11, 9, 12, 10], [10, 14, 13, 12, 11]]
theorem j12_5555555_k13s_dec : IsDecomp (edges .s4 12) j12_5555555_k13s := isDecomp_strip (by decide +kernel)
theorem j12_5555555_k13s_side : StarM .s4 12 13 (j12_5555555_k13s.headD []) := by decide +kernel

/-- Additional computer-found certificate, not in V: `J8 → 55, 7`. -/
def j8_55555_k7 : List (List ℕ) := [[0, 3, 2, 6, 5, 1, 4], [2, 4, 3, 7, 5], [3, 5, 4, 7, 6], [4, 6, 9, 5, 8], [6, 8, 7, 9, 10], [7, 10, 8, 9, 11]]
theorem j8_55555_k7_dec : IsDecomp (edges .s4 8) j8_55555_k7 := isDecomp_strip (by decide +kernel)
theorem j8_55555_k7_side : KPrefix 7 (j8_55555_k7.headD []) := by decide +kernel

/-- Additional computer-found certificate, not in V: `J7 → 32, 53, 7`. -/
def j7_33555_k7 : List (List ℕ) := [[0, 3, 2, 6, 5, 1, 4], [2, 4, 5], [3, 4, 6], [3, 5, 8, 4, 7], [5, 7, 6, 8, 9], [6, 9, 7, 8, 10]]
theorem j7_33555_k7_dec : IsDecomp (edges .s4 7) j7_33555_k7 := isDecomp_strip (by decide +kernel)
theorem j7_33555_k7_side : KPrefix 7 (j7_33555_k7.headD []) := by decide +kernel

end Alspach.JFW.Sof4
