module

public import Alspach.KS34CaseCCore

@[expose] public section

/-! # KS34: Case C, C4, Table 26 (t = 13 … 36) (generated from V's tables)

One theorem `caseC_t` per `t`: V's Table 26 partition of `S_t` into `t` difference triples, read `n`-free (`FreeOK`), and an H4 Lemma
93 (t ≡ 2, 3 mod 4) or 94 (t ≡ 0, 1 mod 4) tail. -/

namespace Alspach
namespace KS34

/-- Case C4, `t = 13` (Table 26, V appendix line 7177). -/
theorem caseC_13 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 13 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 13 q h) :=
  c4J (t := 13) (ps := [.tri 6 26 32, .tri 8 27 35, .tri 9 25 34, .tri 10 31 41, .tri 11 33 44, .tri 12 24 36, .tri 13 29 42, .tri 14 23 37, .tri 15 28 43, .tri 16 30 46, .tri 17 21 38, .tri 18 22 40, .tri 19 20 39])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 14` (Table 26, V appendix line 7177). -/
theorem caseC_14 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 14 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 14 q h) :=
  c4I (t := 14) (ps := [.tri 6 25 31, .tri 8 28 36, .tri 9 29 38, .tri 10 27 37, .tri 11 33 44, .tri 12 35 47, .tri 13 32 45, .tri 14 34 48, .tri 15 24 39, .tri 16 30 46, .tri 17 26 43, .tri 18 22 40, .tri 19 23 42, .tri 20 21 41])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 15` (Table 26, V appendix line 7177). -/
theorem caseC_15 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 15 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 15 q h) :=
  c4I (t := 15) (ps := [.tri 6 23 29, .tri 8 30 38, .tri 9 31 40, .tri 10 36 46, .tri 11 28 39, .tri 12 35 47, .tri 13 37 50, .tri 14 27 41, .tri 15 34 49, .tri 16 32 48, .tri 17 25 42, .tri 18 33 51, .tri 19 26 45, .tri 20 24 44, .tri 21 22 43])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 16` (Table 26, V appendix line 7190). -/
theorem caseC_16 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 16 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 16 q h) :=
  c4J (t := 16) (ps := [.tri 6 20 26, .tri 8 32 40, .tri 9 33 42, .tri 10 31 41, .tri 11 37 48, .tri 12 38 50, .tri 13 30 43, .tri 14 39 53, .tri 15 29 44, .tri 16 35 51, .tri 17 28 45, .tri 18 34 52, .tri 19 36 55, .tri 21 25 46, .tri 22 27 49, .tri 23 24 47])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 17` (Table 26, V appendix line 7190). -/
theorem caseC_17 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 17 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 17 q h) :=
  c4J (t := 17) (ps := [.tri 6 17 23, .tri 8 34 42, .tri 9 35 44, .tri 10 33 43, .tri 11 36 47, .tri 12 41 53, .tri 13 32 45, .tri 14 40 54, .tri 15 31 46, .tri 16 39 55, .tri 18 30 48, .tri 19 37 56, .tri 20 38 58, .tri 21 28 49, .tri 22 29 51, .tri 24 26 50, .tri 25 27 52])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 18` (Table 26, V appendix line 7190). -/
theorem caseC_18 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 18 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 18 q h) :=
  c4I (t := 18) (ps := [.tri 6 14 20, .tri 8 36 44, .tri 9 37 46, .tri 10 35 45, .tri 11 38 49, .tri 12 43 55, .tri 13 34 47, .tri 15 33 48, .tri 16 41 57, .tri 17 42 59, .tri 18 40 58, .tri 19 31 50, .tri 21 39 60, .tri 22 29 51, .tri 23 30 53, .tri 24 32 56, .tri 25 27 52, .tri 26 28 54])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 19` (Table 26, V appendix line 7190). -/
theorem caseC_19 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 19 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 19 q h) :=
  c4I (t := 19) (ps := [.tri 6 10 16, .tri 8 38 46, .tri 9 39 48, .tri 11 36 47, .tri 12 37 49, .tri 13 44 57, .tri 14 45 59, .tri 15 35 50, .tri 17 34 51, .tri 18 42 60, .tri 19 43 62, .tri 20 32 52, .tri 21 40 61, .tri 22 41 63, .tri 23 30 53, .tri 24 31 55, .tri 25 33 58, .tri 26 28 54, .tri 27 29 56])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 20` (Table 26, V appendix line 7190). -/
theorem caseC_20 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 20 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 20 q h) :=
  c4J (t := 20) (ps := [.tri 6 9 15, .tri 8 39 47, .tri 10 38 48, .tri 11 41 52, .tri 12 37 49, .tri 13 40 53, .tri 14 36 50, .tri 16 51 67, .tri 17 44 61, .tri 18 46 64, .tri 19 43 62, .tri 20 45 65, .tri 21 42 63, .tri 22 32 54, .tri 23 35 58, .tri 24 31 55, .tri 25 34 59, .tri 26 30 56, .tri 27 33 60, .tri 28 29 57])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 21` (Table 26, V appendix line 7190). -/
theorem caseC_21 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 21 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 21 q h) :=
  c4J (t := 21) (ps := [.tri 6 8 14, .tri 9 40 49, .tri 10 41 51, .tri 11 39 50, .tri 12 42 54, .tri 13 57 70, .tri 15 37 52, .tri 16 46 62, .tri 17 36 53, .tri 18 48 66, .tri 19 45 64, .tri 20 35 55, .tri 21 47 68, .tri 22 43 65, .tri 23 44 67, .tri 24 32 56, .tri 25 38 63, .tri 26 34 60, .tri 27 31 58, .tri 28 33 61, .tri 29 30 59])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 22` (Table 26, V appendix line 7190). -/
theorem caseC_22 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 22 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 22 q h) :=
  c4I (t := 22) (ps := [.tri 6 65 71, .tri 8 10 18, .tri 9 41 50, .tri 11 40 51, .tri 12 42 54, .tri 13 39 52, .tri 14 43 57, .tri 15 49 64, .tri 16 53 69, .tri 17 38 55, .tri 19 37 56, .tri 20 46 66, .tri 21 47 68, .tri 22 36 58, .tri 23 44 67, .tri 24 48 72, .tri 25 45 70, .tri 26 33 59, .tri 27 35 62, .tri 28 32 60, .tri 29 34 63, .tri 30 31 61])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 23` (Table 26, V appendix line 7190). -/
theorem caseC_23 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 23 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 23 q h) :=
  c4I (t := 23) (ps := [.tri 6 21 27, .tri 8 20 28, .tri 9 40 49, .tri 10 46 56, .tri 11 47 58, .tri 12 45 57, .tri 13 48 61, .tri 14 50 64, .tri 15 44 59, .tri 16 54 70, .tri 17 43 60, .tri 18 55 73, .tri 19 53 72, .tri 22 52 74, .tri 23 39 62, .tri 24 51 75, .tri 25 38 63, .tri 26 42 68, .tri 29 36 65, .tri 30 41 71, .tri 31 35 66, .tri 32 37 69, .tri 33 34 67])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 24` (Table 26, V appendix line 7190). -/
theorem caseC_24 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 24 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 24 q h) :=
  c4J (t := 24) (ps := [.tri 6 22 28, .tri 8 21 29, .tri 9 35 44, .tri 10 48 58, .tri 11 49 60, .tri 12 47 59, .tri 13 50 63, .tri 14 51 65, .tri 15 46 61, .tri 16 55 71, .tri 17 45 62, .tri 18 57 75, .tri 19 54 73, .tri 20 56 76, .tri 23 41 64, .tri 24 42 66, .tri 25 52 77, .tri 26 53 79, .tri 27 40 67, .tri 30 38 68, .tri 31 43 74, .tri 32 37 69, .tri 33 39 72, .tri 34 36 70])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 25` (Table 26, V appendix line 7190). -/
theorem caseC_25 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 25 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 25 q h) :=
  c4J (t := 25) (ps := [.tri 6 23 29, .tri 8 22 30, .tri 9 51 60, .tri 10 52 62, .tri 11 28 39, .tri 12 49 61, .tri 13 50 63, .tri 14 53 67, .tri 15 54 69, .tri 16 48 64, .tri 17 57 74, .tri 18 47 65, .tri 19 59 78, .tri 20 46 66, .tri 21 58 79, .tri 24 44 68, .tri 25 55 80, .tri 26 56 82, .tri 27 43 70, .tri 31 40 71, .tri 32 45 77, .tri 33 42 75, .tri 34 38 72, .tri 35 41 76, .tri 36 37 73])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 26` (Table 26, V appendix line 7190). -/
theorem caseC_26 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 26 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 26 q h) :=
  c4I (t := 26) (ps := [.tri 6 24 30, .tri 8 23 31, .tri 9 25 34, .tri 10 52 62, .tri 11 53 64, .tri 12 51 63, .tri 13 54 67, .tri 14 55 69, .tri 15 50 65, .tri 16 56 72, .tri 17 49 66, .tri 18 60 78, .tri 19 61 80, .tri 20 48 68, .tri 21 58 79, .tri 22 59 81, .tri 26 44 70, .tri 27 57 84, .tri 28 43 71, .tri 29 45 74, .tri 32 41 73, .tri 33 42 75, .tri 35 47 82, .tri 36 40 76, .tri 37 46 83, .tri 38 39 77])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 27` (Table 26, V appendix line 7237). -/
theorem caseC_27 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 27 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 27 q h) :=
  c4I (t := 27) (ps := [.tri 6 22 28, .tri 8 23 31, .tri 9 55 64, .tri 10 56 66, .tri 11 21 32, .tri 12 53 65, .tri 13 54 67, .tri 14 57 71, .tri 15 58 73, .tri 16 52 68, .tri 17 63 80, .tri 18 51 69, .tri 19 62 81, .tri 20 50 70, .tri 24 48 72, .tri 25 60 85, .tri 26 61 87, .tri 27 59 86, .tri 29 45 74, .tri 30 46 76, .tri 33 42 75, .tri 34 43 77, .tri 35 49 84, .tri 36 47 83, .tri 37 41 78, .tri 38 44 82, .tri 39 40 79])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 28` (Table 26, V appendix line 7237). -/
theorem caseC_28 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 28 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 28 q h) :=
  c4J (t := 28) (ps := [.tri 6 15 21, .tri 8 24 32, .tri 9 57 66, .tri 10 23 33, .tri 11 56 67, .tri 12 58 70, .tri 13 55 68, .tri 14 59 73, .tri 16 53 69, .tri 17 54 71, .tri 18 62 80, .tri 19 65 84, .tri 20 52 72, .tri 22 64 86, .tri 25 49 74, .tri 26 63 89, .tri 27 48 75, .tri 28 60 88, .tri 29 47 76, .tri 30 61 91, .tri 31 46 77, .tri 34 44 78, .tri 35 50 85, .tri 36 51 87, .tri 37 42 79, .tri 38 45 83, .tri 39 43 82, .tri 40 41 81])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 29` (Table 26, V appendix line 7237). -/
theorem caseC_29 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 29 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 29 q h) :=
  c4J (t := 29) (ps := [.tri 6 25 31, .tri 8 26 34, .tri 9 24 33, .tri 10 55 65, .tri 11 57 68, .tri 12 82 94, .tri 13 56 69, .tri 14 58 72, .tri 15 59 74, .tri 16 54 70, .tri 17 60 77, .tri 18 53 71, .tri 19 61 80, .tri 20 64 84, .tri 21 52 73, .tri 22 66 88, .tri 23 67 90, .tri 27 48 75, .tri 28 63 91, .tri 29 47 76, .tri 30 62 92, .tri 32 46 78, .tri 35 44 79, .tri 36 51 87, .tri 37 49 86, .tri 38 43 81, .tri 39 50 89, .tri 40 45 85, .tri 41 42 83])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 30` (Table 26, V appendix line 7237). -/
theorem caseC_30 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 30 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 30 q h) :=
  c4I (t := 30) (ps := [.tri 6 18 24, .tri 8 26 34, .tri 9 58 67, .tri 10 25 35, .tri 11 59 70, .tri 12 84 96, .tri 13 60 73, .tri 14 57 71, .tri 15 61 76, .tri 16 56 72, .tri 17 62 79, .tri 19 55 74, .tri 20 69 89, .tri 21 54 75, .tri 22 65 87, .tri 23 68 91, .tri 27 50 77, .tri 28 66 94, .tri 29 49 78, .tri 30 63 93, .tri 31 64 95, .tri 32 48 80, .tri 33 53 86, .tri 36 45 81, .tri 37 46 83, .tri 38 44 82, .tri 39 51 90, .tri 40 52 92, .tri 41 47 88, .tri 42 43 85])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 31` (Table 26, V appendix line 7237). -/
theorem caseC_31 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 31 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 31 q h) :=
  c4I (t := 31) (ps := [.tri 6 30 36, .tri 8 29 37, .tri 9 61 70, .tri 10 28 38, .tri 11 63 74, .tri 12 27 39, .tri 13 59 72, .tri 14 62 76, .tri 15 60 75, .tri 16 64 80, .tri 17 65 82, .tri 18 66 84, .tri 19 68 87, .tri 20 58 78, .tri 21 77 98, .tri 22 57 79, .tri 23 71 94, .tri 24 73 97, .tri 25 56 81, .tri 26 69 95, .tri 31 52 83, .tri 32 67 99, .tri 33 53 86, .tri 34 51 85, .tri 35 54 89, .tri 40 48 88, .tri 41 55 96, .tri 42 50 92, .tri 43 47 90, .tri 44 49 93, .tri 45 46 91])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 32` (Table 26, V appendix line 7237). -/
theorem caseC_32 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 32 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 32 q h) :=
  c4J (t := 32) (ps := [.tri 6 31 37, .tri 8 30 38, .tri 9 54 63, .tri 10 29 39, .tri 11 65 76, .tri 12 28 40, .tri 13 61 74, .tri 14 64 78, .tri 15 62 77, .tri 16 66 82, .tri 17 67 84, .tri 18 68 86, .tri 19 69 88, .tri 20 60 80, .tri 21 79 100, .tri 22 59 81, .tri 23 72 95, .tri 24 73 97, .tri 25 58 83, .tri 26 75 101, .tri 27 71 98, .tri 32 53 85, .tri 33 70 103, .tri 34 55 89, .tri 35 52 87, .tri 36 56 92, .tri 41 49 90, .tri 42 57 99, .tri 43 48 91, .tri 44 50 94, .tri 45 51 96, .tri 46 47 93])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 33` (Table 26, V appendix line 7237). -/
theorem caseC_33 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 33 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 33 q h) :=
  c4J (t := 33) (ps := [.tri 6 32 38, .tri 8 31 39, .tri 9 47 56, .tri 10 30 40, .tri 11 65 76, .tri 12 29 41, .tri 13 66 79, .tri 14 64 78, .tri 15 67 82, .tri 16 68 84, .tri 17 63 80, .tri 18 69 87, .tri 19 70 89, .tri 20 71 91, .tri 21 62 83, .tri 22 81 103, .tri 23 77 100, .tri 24 61 85, .tri 25 74 99, .tri 26 60 86, .tri 27 75 102, .tri 28 73 101, .tri 33 55 88, .tri 34 72 106, .tri 35 57 92, .tri 36 54 90, .tri 37 58 95, .tri 42 51 93, .tri 43 53 96, .tri 44 50 94, .tri 45 59 104, .tri 46 52 98, .tri 48 49 97])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 34` (Table 26, V appendix line 7237). -/
theorem caseC_34 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 34 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 34 q h) :=
  c4I (t := 34) (ps := [.tri 6 33 39, .tri 8 32 40, .tri 9 69 78, .tri 10 31 41, .tri 11 38 49, .tri 12 30 42, .tri 13 67 80, .tri 14 68 82, .tri 15 66 81, .tri 16 70 86, .tri 17 71 88, .tri 18 72 90, .tri 19 65 84, .tri 20 73 93, .tri 21 64 85, .tri 22 74 96, .tri 23 75 98, .tri 24 63 87, .tri 25 83 108, .tri 26 77 103, .tri 27 62 89, .tri 28 79 107, .tri 29 76 105, .tri 34 57 91, .tri 35 59 94, .tri 36 56 92, .tri 37 58 95, .tri 43 54 97, .tri 44 60 104, .tri 45 61 106, .tri 46 53 99, .tri 47 55 102, .tri 48 52 100, .tri 50 51 101])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 35` (Table 26, V appendix line 7285). -/
theorem caseC_35 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 35 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 35 q h) :=
  c4I (t := 35) (ps := [.tri 6 35 41, .tri 8 34 42, .tri 9 36 45, .tri 10 33 43, .tri 11 69 80, .tri 12 32 44, .tri 13 68 81, .tri 14 70 84, .tri 15 67 82, .tri 16 71 87, .tri 17 66 83, .tri 18 72 90, .tri 19 73 92, .tri 20 74 94, .tri 21 65 86, .tri 22 89 111, .tri 23 75 98, .tri 24 64 88, .tri 25 85 110, .tri 26 76 102, .tri 27 78 105, .tri 28 63 91, .tri 29 79 108, .tri 30 77 107, .tri 31 62 93, .tri 37 58 95, .tri 38 59 97, .tri 39 57 96, .tri 40 60 100, .tri 46 53 99, .tri 47 54 101, .tri 48 61 109, .tri 49 55 104, .tri 50 56 106, .tri 51 52 103])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 36` (Table 26, V appendix line 7285). -/
theorem caseC_36 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 36 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 36 q h) :=
  c4J (t := 36) (ps := [.tri 6 35 41, .tri 8 34 42, .tri 9 40 49, .tri 10 33 43, .tri 11 69 80, .tri 12 32 44, .tri 13 71 84, .tri 14 68 82, .tri 15 70 85, .tri 16 72 88, .tri 17 73 90, .tri 18 97 115, .tri 19 67 86, .tri 20 74 94, .tri 21 75 96, .tri 22 77 99, .tri 23 66 89, .tri 24 87 111, .tri 25 83 108, .tri 26 65 91, .tri 27 79 106, .tri 28 64 92, .tri 29 78 107, .tri 30 63 93, .tri 31 81 112, .tri 36 59 95, .tri 37 76 113, .tri 38 60 98, .tri 39 61 100, .tri 45 56 101, .tri 46 57 103, .tri 47 55 102, .tri 48 62 110, .tri 50 54 104, .tri 51 58 109, .tri 52 53 105])
    (by decide +kernel) (by decide) h2 hs

end KS34
end Alspach
