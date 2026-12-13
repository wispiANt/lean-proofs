module

public import Alspach.KS34CaseCCore

@[expose] public section

/-! # KS34: Case C, C4, Table 26 (t = 37 … 60) (generated from V's tables)

One theorem `caseC_t` per `t`: V's Table 26 partitions for `t = 37, …, 60` of `S_t` into `t`
difference triples, with a computer-found replacement for the missing `t = 45` row, read `n`-free
(`FreeOK`), and an H4 Lemma 93 (t ≡ 2, 3 mod 4) or 94 (t ≡ 0, 1 mod 4) tail. -/

namespace Alspach
namespace KS34

/-- Case C4, `t = 37` (Table 26, V appendix line 7285). -/
theorem caseC_37 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 37 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 37 q h) :=
  c4J (t := 37) (ps := [.tri 6 34 40, .tri 8 35 43, .tri 9 33 42, .tri 10 72 82, .tri 11 73 84, .tri 12 32 44, .tri 13 74 87, .tri 14 31 45, .tri 15 71 86, .tri 16 75 91, .tri 17 76 93, .tri 18 70 88, .tri 19 99 118, .tri 20 77 97, .tri 21 69 90, .tri 22 79 101, .tri 23 80 103, .tri 24 68 92, .tri 25 85 110, .tri 26 89 115, .tri 27 67 94, .tri 28 81 109, .tri 29 66 95, .tri 30 83 113, .tri 36 60 96, .tri 37 61 98, .tri 38 78 116, .tri 39 63 102, .tri 41 59 100, .tri 46 58 104, .tri 47 64 111, .tri 48 57 105, .tri 49 65 114, .tri 50 62 112, .tri 51 55 106, .tri 52 56 108, .tri 53 54 107])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 38` (Table 26, V appendix line 7285). -/
theorem caseC_38 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 38 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 38 q h) :=
  c4I (t := 38) (ps := [.tri 6 37 43, .tri 8 36 44, .tri 9 39 48, .tri 10 35 45, .tri 11 38 49, .tri 12 34 46, .tri 13 76 89, .tri 14 77 91, .tri 15 75 90, .tri 16 78 94, .tri 17 79 96, .tri 18 74 92, .tri 19 80 99, .tri 20 73 93, .tri 21 81 102, .tri 22 82 104, .tri 23 72 95, .tri 24 83 107, .tri 25 84 109, .tri 26 71 97, .tri 27 85 112, .tri 28 70 98, .tri 29 86 115, .tri 30 87 117, .tri 31 69 100, .tri 32 88 120, .tri 33 68 101, .tri 40 63 103, .tri 41 64 105, .tri 42 66 108, .tri 47 59 106, .tri 50 60 110, .tri 51 67 118, .tri 52 62 114, .tri 53 58 111, .tri 54 65 119, .tri 55 61 116, .tri 56 57 113])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 39` (Table 26, V appendix line 7285). -/
theorem caseC_39 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 39 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 39 q h) :=
  c4I (t := 39) (ps := [.tri 6 36 42, .tri 8 35 43, .tri 9 37 46, .tri 10 38 48, .tri 11 34 45, .tri 12 79 91, .tri 13 80 93, .tri 14 33 47, .tri 15 77 92, .tri 16 78 94, .tri 17 81 98, .tri 18 82 100, .tri 19 76 95, .tri 20 83 103, .tri 21 75 96, .tri 22 84 106, .tri 23 74 97, .tri 24 85 109, .tri 25 86 111, .tri 26 73 99, .tri 27 87 114, .tri 28 90 118, .tri 29 72 101, .tri 30 89 119, .tri 31 71 102, .tri 32 88 120, .tri 39 65 104, .tri 40 67 107, .tri 41 64 105, .tri 44 66 110, .tri 49 59 108, .tri 50 62 112, .tri 51 70 121, .tri 52 61 113, .tri 53 69 122, .tri 54 63 117, .tri 55 68 123, .tri 56 60 116, .tri 57 58 115])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 40` (Table 26, V appendix line 7285). -/
theorem caseC_40 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 40 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 40 q h) :=
  c4J (t := 40) (ps := [.tri 6 47 53, .tri 8 46 54, .tri 9 48 57, .tri 10 45 55, .tri 11 50 61, .tri 12 44 56, .tri 13 82 95, .tri 14 83 97, .tri 15 43 58, .tri 16 80 96, .tri 17 42 59, .tri 18 81 99, .tri 19 79 98, .tri 20 84 104, .tri 21 91 112, .tri 22 78 100, .tri 23 90 113, .tri 24 77 101, .tri 25 89 114, .tri 26 76 102, .tri 27 92 119, .tri 28 75 103, .tri 29 87 116, .tri 30 94 124, .tri 31 74 105, .tri 32 93 125, .tri 33 73 106, .tri 34 86 120, .tri 35 88 123, .tri 36 85 121, .tri 37 70 107, .tri 38 72 110, .tri 39 69 108, .tri 40 71 111, .tri 41 68 109, .tri 49 66 115, .tri 51 67 118, .tri 52 65 117, .tri 60 62 122, .tri 63 64 127])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 41` (Table 26, V appendix line 7329). -/
theorem caseC_41 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 41 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 41 q h) :=
  c4J (t := 41) (ps := [.tri 6 35 41, .tri 8 34 42, .tri 9 36 45, .tri 10 33 43, .tri 11 84 95, .tri 12 32 44, .tri 13 83 96, .tri 14 85 99, .tri 15 31 46, .tri 16 81 97, .tri 17 86 103, .tri 18 80 98, .tri 19 82 101, .tri 20 87 107, .tri 21 79 100, .tri 22 88 110, .tri 23 89 112, .tri 24 78 102, .tri 25 91 116, .tri 26 94 120, .tri 27 77 104, .tri 28 93 121, .tri 29 76 105, .tri 30 92 122, .tri 37 69 106, .tri 38 70 108, .tri 39 72 111, .tri 40 90 130, .tri 47 62 109, .tri 48 65 113, .tri 49 66 115, .tri 50 64 114, .tri 51 75 126, .tri 52 71 123, .tri 53 74 127, .tri 54 63 117, .tri 55 73 128, .tri 56 68 124, .tri 57 61 118, .tri 58 67 125, .tri 59 60 119])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 42` (Table 26, V appendix line 7329). -/
theorem caseC_42 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 42 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 42 q h) :=
  c4I (t := 42) (ps := [.tri 6 51 57, .tri 8 50 58, .tri 9 52 61, .tri 10 49 59, .tri 11 53 64, .tri 12 48 60, .tri 13 87 100, .tri 14 88 102, .tri 15 47 62, .tri 16 85 101, .tri 17 46 63, .tri 18 86 104, .tri 19 84 103, .tri 20 89 109, .tri 21 45 66, .tri 22 83 105, .tri 23 96 119, .tri 24 82 106, .tri 25 95 120, .tri 26 81 107, .tri 27 94 121, .tri 28 80 108, .tri 29 93 122, .tri 30 99 129, .tri 31 79 110, .tri 32 98 130, .tri 33 78 111, .tri 34 97 131, .tri 35 91 126, .tri 36 92 128, .tri 37 90 127, .tri 38 74 112, .tri 39 77 116, .tri 40 73 113, .tri 41 76 117, .tri 42 72 114, .tri 43 75 118, .tri 44 71 115, .tri 54 69 123, .tri 55 70 125, .tri 56 68 124, .tri 65 67 132])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 43` (Table 26, V appendix line 7329). -/
theorem caseC_43 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 43 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 43 q h) :=
  c4I (t := 43) (ps := [.tri 6 40 46, .tri 8 41 49, .tri 9 39 48, .tri 10 42 52, .tri 11 89 100, .tri 12 38 50, .tri 13 88 101, .tri 14 37 51, .tri 15 87 102, .tri 16 90 106, .tri 17 36 53, .tri 18 85 103, .tri 19 86 105, .tri 20 84 104, .tri 21 91 112, .tri 22 92 114, .tri 23 93 116, .tri 24 83 107, .tri 25 94 119, .tri 26 82 108, .tri 27 95 122, .tri 28 81 109, .tri 29 96 125, .tri 30 80 110, .tri 31 97 128, .tri 32 79 111, .tri 33 98 131, .tri 34 99 133, .tri 35 78 113, .tri 43 72 115, .tri 44 73 117, .tri 45 75 120, .tri 47 71 118, .tri 54 67 121, .tri 55 68 123, .tri 56 74 130, .tri 57 77 134, .tri 58 66 124, .tri 59 76 135, .tri 60 69 129, .tri 61 65 126, .tri 62 70 132, .tri 63 64 127])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 44` (Table 26, V appendix line 7329). -/
theorem caseC_44 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 44 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 44 q h) :=
  c4J (t := 44) (ps := [.tri 6 40 46, .tri 8 39 47, .tri 9 41 50, .tri 10 38 48, .tri 11 42 53, .tri 12 37 49, .tri 13 89 102, .tri 14 90 104, .tri 15 36 51, .tri 16 87 103, .tri 17 88 105, .tri 18 91 109, .tri 19 92 111, .tri 20 86 106, .tri 21 93 114, .tri 22 85 107, .tri 23 94 117, .tri 24 84 108, .tri 25 95 120, .tri 26 96 122, .tri 27 83 110, .tri 28 97 125, .tri 29 98 127, .tri 30 82 112, .tri 31 100 131, .tri 32 81 113, .tri 33 99 132, .tri 34 101 135, .tri 35 80 115, .tri 43 73 116, .tri 44 74 118, .tri 45 76 121, .tri 52 67 119, .tri 54 69 123, .tri 55 71 126, .tri 56 68 124, .tri 57 77 134, .tri 58 72 130, .tri 59 78 137, .tri 60 79 139, .tri 61 75 136, .tri 62 66 128, .tri 63 70 133, .tri 64 65 129])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 45` (Table 26, computer search). -/
theorem caseC_45 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 45 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 45 q h) :=
  c4J (t := 45) (ps := [.tri 6 120 126, .tri 8 92 100, .tri 9 113 122, .tri 10 42 52, .tri 11 98 109, .tri 12 78 90, .tri 13 114 127, .tri 14 116 130, .tri 15 119 134, .tri 16 91 107, .tri 17 65 82, .tri 18 118 136, .tri 19 51 70, .tri 20 103 123, .tri 21 111 132, .tri 22 75 97, .tri 23 62 85, .tri 24 104 128, .tri 25 68 93, .tri 26 30 56, .tri 27 57 84, .tri 28 105 133, .tri 29 86 115, .tri 31 94 125, .tri 32 67 99, .tri 33 88 121, .tri 34 49 83, .tri 35 54 89, .tri 36 45 81, .tri 37 73 110, .tri 38 101 139, .tri 39 69 108, .tri 40 72 112, .tri 41 61 102, .tri 43 95 138, .tri 44 87 131, .tri 46 50 96, .tri 47 59 106, .tri 48 76 124, .tri 53 64 117, .tri 55 80 135, .tri 58 71 129, .tri 60 77 137, .tri 63 79 142, .tri 66 74 140])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 46` (Table 26, V appendix line 7329). -/
theorem caseC_46 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 46 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 46 q h) :=
  c4I (t := 46) (ps := [.tri 6 58 64, .tri 8 57 65, .tri 9 59 68, .tri 10 56 66, .tri 11 60 71, .tri 12 55 67, .tri 13 61 74, .tri 14 96 110, .tri 15 54 69, .tri 16 95 111, .tri 17 97 114, .tri 18 94 112, .tri 19 53 72, .tri 20 93 113, .tri 21 52 73, .tri 22 98 120, .tri 23 92 115, .tri 24 51 75, .tri 25 91 116, .tri 26 106 132, .tri 27 90 117, .tri 28 107 135, .tri 29 89 118, .tri 30 104 134, .tri 31 88 119, .tri 32 109 141, .tri 33 103 136, .tri 34 87 121, .tri 35 108 143, .tri 36 86 122, .tri 37 100 137, .tri 38 101 139, .tri 39 105 144, .tri 40 102 142, .tri 41 99 140, .tri 42 81 123, .tri 43 82 125, .tri 44 80 124, .tri 45 84 129, .tri 46 85 131, .tri 47 83 130, .tri 48 78 126, .tri 49 79 128, .tri 50 77 127, .tri 62 76 138, .tri 63 70 133])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 47` (Table 26, V appendix line 7372). -/
theorem caseC_47 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 47 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 47 q h) :=
  c4I (t := 47) (ps := [.tri 6 71 77, .tri 8 117 125, .tri 9 69 78, .tri 10 116 126, .tri 11 68 79, .tri 12 115 127, .tri 13 67 80, .tri 14 114 128, .tri 15 66 81, .tri 16 113 129, .tri 17 65 82, .tri 18 112 130, .tri 19 64 83, .tri 20 111 131, .tri 21 63 84, .tri 22 110 132, .tri 23 62 85, .tri 24 98 122, .tri 25 109 134, .tri 26 61 87, .tri 27 108 135, .tri 28 60 88, .tri 29 107 136, .tri 30 59 89, .tri 31 106 137, .tri 32 58 90, .tri 33 105 138, .tri 34 57 91, .tri 35 104 139, .tri 36 56 92, .tri 37 103 140, .tri 38 55 93, .tri 39 102 141, .tri 40 54 94, .tri 41 101 142, .tri 42 76 118, .tri 43 100 143, .tri 44 75 119, .tri 45 99 144, .tri 46 74 120, .tri 47 86 133, .tri 48 97 145, .tri 49 72 121, .tri 50 96 146, .tri 51 73 124, .tri 52 95 147, .tri 53 70 123])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 48` (Table 26, V appendix line 7372). -/
theorem caseC_48 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 48 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 48 q h) :=
  c4J (t := 48) (ps := [.tri 6 125 131, .tri 8 124 132, .tri 9 74 83, .tri 10 72 82, .tri 11 70 81, .tri 12 121 133, .tri 13 122 135, .tri 14 120 134, .tri 15 71 86, .tri 16 69 85, .tri 17 67 84, .tri 18 118 136, .tri 19 119 138, .tri 20 117 137, .tri 21 68 89, .tri 22 65 87, .tri 23 80 103, .tri 24 115 139, .tri 25 88 113, .tri 26 78 104, .tri 27 102 129, .tri 28 114 142, .tri 29 63 92, .tri 30 64 94, .tri 31 62 93, .tri 32 111 143, .tri 33 112 145, .tri 34 110 144, .tri 35 60 95, .tri 36 61 97, .tri 37 59 96, .tri 38 108 146, .tri 39 109 148, .tri 40 107 147, .tri 41 57 98, .tri 42 58 100, .tri 43 56 99, .tri 44 105 149, .tri 45 106 151, .tri 46 77 123, .tri 47 54 101, .tri 48 79 127, .tri 49 91 140, .tri 50 66 116, .tri 51 90 141, .tri 52 76 128, .tri 53 73 126, .tri 55 75 130])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 49` (Table 26, V appendix line 7372). -/
theorem caseC_49 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 49 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 49 q h) :=
  c4J (t := 49) (ps := [.tri 6 43 49, .tri 8 42 50, .tri 9 44 53, .tri 10 45 55, .tri 11 41 52, .tri 12 101 113, .tri 13 102 115, .tri 14 40 54, .tri 15 99 114, .tri 16 100 116, .tri 17 39 56, .tri 18 103 121, .tri 19 38 57, .tri 20 97 117, .tri 21 98 119, .tri 22 96 118, .tri 23 104 127, .tri 24 105 129, .tri 25 95 120, .tri 26 106 132, .tri 27 107 134, .tri 28 94 122, .tri 29 108 137, .tri 30 93 123, .tri 31 109 140, .tri 32 92 124, .tri 33 112 145, .tri 34 91 125, .tri 35 111 146, .tri 36 90 126, .tri 37 110 147, .tri 46 82 128, .tri 47 83 130, .tri 48 85 133, .tri 51 80 131, .tri 58 77 135, .tri 59 79 138, .tri 60 76 136, .tri 61 78 139, .tri 62 86 148, .tri 63 87 150, .tri 64 88 152, .tri 65 89 154, .tri 66 75 141, .tri 67 84 151, .tri 68 81 149, .tri 69 73 142, .tri 70 74 144, .tri 71 72 143])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 50` (Table 26, V appendix line 7372). -/
theorem caseC_50 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 50 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 50 q h) :=
  c4I (t := 50) (ps := [.tri 6 77 83, .tri 8 129 137, .tri 9 76 85, .tri 10 128 138, .tri 11 75 86, .tri 12 127 139, .tri 13 74 87, .tri 14 126 140, .tri 15 73 88, .tri 16 125 141, .tri 17 72 89, .tri 18 124 142, .tri 19 71 90, .tri 20 123 143, .tri 21 70 91, .tri 22 122 144, .tri 23 69 92, .tri 24 121 145, .tri 25 93 118, .tri 26 105 131, .tri 27 107 134, .tri 28 80 108, .tri 29 66 95, .tri 30 117 147, .tri 31 65 96, .tri 32 116 148, .tri 33 64 97, .tri 34 115 149, .tri 35 63 98, .tri 36 114 150, .tri 37 62 99, .tri 38 113 151, .tri 39 61 100, .tri 40 112 152, .tri 41 60 101, .tri 42 111 153, .tri 43 59 102, .tri 44 110 154, .tri 45 58 103, .tri 46 109 155, .tri 47 57 104, .tri 48 82 130, .tri 49 84 133, .tri 50 106 156, .tri 51 68 119, .tri 52 94 146, .tri 53 67 120, .tri 54 78 132, .tri 55 81 136, .tri 56 79 135])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 51` (Table 26, V appendix line 7411). -/
theorem caseC_51 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 51 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 51 q h) :=
  c4I (t := 51) (ps := [.tri 6 77 83, .tri 8 127 135, .tri 9 75 84, .tri 10 126 136, .tri 11 74 85, .tri 12 125 137, .tri 13 73 86, .tri 14 124 138, .tri 15 72 87, .tri 16 123 139, .tri 17 71 88, .tri 18 122 140, .tri 19 70 89, .tri 20 121 141, .tri 21 69 90, .tri 22 120 142, .tri 23 68 91, .tri 24 119 143, .tri 25 67 92, .tri 26 106 132, .tri 27 118 145, .tri 28 66 94, .tri 29 117 146, .tri 30 65 95, .tri 31 116 147, .tri 32 64 96, .tri 33 115 148, .tri 34 63 97, .tri 35 114 149, .tri 36 62 98, .tri 37 113 150, .tri 38 61 99, .tri 39 112 151, .tri 40 60 100, .tri 41 111 152, .tri 42 59 101, .tri 43 110 153, .tri 44 58 102, .tri 45 109 154, .tri 46 82 128, .tri 47 108 155, .tri 48 81 129, .tri 49 107 156, .tri 50 80 130, .tri 51 93 144, .tri 52 105 157, .tri 53 78 131, .tri 54 104 158, .tri 55 79 134, .tri 56 103 159, .tri 57 76 133])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 52` (Table 26, V appendix line 7411). -/
theorem caseC_52 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 52 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 52 q h) :=
  c4J (t := 52) (ps := [.tri 6 135 141, .tri 8 79 87, .tri 9 133 142, .tri 10 78 88, .tri 11 132 143, .tri 12 77 89, .tri 13 131 144, .tri 14 76 90, .tri 15 130 145, .tri 16 75 91, .tri 17 129 146, .tri 18 74 92, .tri 19 128 147, .tri 20 73 93, .tri 21 127 148, .tri 22 72 94, .tri 23 126 149, .tri 24 71 95, .tri 25 86 111, .tri 26 124 150, .tri 27 96 123, .tri 28 84 112, .tri 29 110 139, .tri 30 68 98, .tri 31 69 100, .tri 32 121 153, .tri 33 122 155, .tri 34 120 154, .tri 35 66 101, .tri 36 67 103, .tri 37 65 102, .tri 38 118 156, .tri 39 119 158, .tri 40 117 157, .tri 41 63 104, .tri 42 64 106, .tri 43 62 105, .tri 44 115 159, .tri 45 116 161, .tri 46 114 160, .tri 47 60 107, .tri 48 61 109, .tri 49 59 108, .tri 50 113 163, .tri 51 83 134, .tri 52 85 137, .tri 53 99 152, .tri 54 97 151, .tri 55 70 125, .tri 56 80 136, .tri 57 81 138, .tri 58 82 140])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 53` (Table 26, V appendix line 7411). -/
theorem caseC_53 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 53 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 53 q h) :=
  c4J (t := 53) (ps := [.tri 6 40 46, .tri 8 39 47, .tri 9 41 50, .tri 10 38 48, .tri 11 42 53, .tri 12 109 121, .tri 13 110 123, .tri 14 37 51, .tri 15 107 122, .tri 16 36 52, .tri 17 108 125, .tri 18 106 124, .tri 19 35 54, .tri 20 111 131, .tri 21 105 126, .tri 22 112 134, .tri 23 104 127, .tri 24 113 137, .tri 25 103 128, .tri 26 114 140, .tri 27 102 129, .tri 28 115 143, .tri 29 101 130, .tri 30 116 146, .tri 31 119 150, .tri 32 100 132, .tri 33 120 153, .tri 34 99 133, .tri 43 92 135, .tri 44 118 162, .tri 45 91 136, .tri 49 117 166, .tri 55 83 138, .tri 56 85 141, .tri 57 82 139, .tri 58 84 142, .tri 59 86 145, .tri 60 87 147, .tri 61 94 155, .tri 62 95 157, .tri 63 81 144, .tri 64 96 160, .tri 65 98 163, .tri 66 90 156, .tri 67 97 164, .tri 68 93 161, .tri 69 89 158, .tri 70 78 148, .tri 71 88 159, .tri 72 77 149, .tri 73 79 152, .tri 74 80 154, .tri 75 76 151])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 54` (Table 26, V appendix line 7411). -/
theorem caseC_54 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 54 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 54 q h) :=
  c4I (t := 54) (ps := [.tri 6 83 89, .tri 8 139 147, .tri 9 82 91, .tri 10 138 148, .tri 11 81 92, .tri 12 137 149, .tri 13 80 93, .tri 14 136 150, .tri 15 79 94, .tri 16 135 151, .tri 17 78 95, .tri 18 134 152, .tri 19 77 96, .tri 20 133 153, .tri 21 76 97, .tri 22 132 154, .tri 23 75 98, .tri 24 131 155, .tri 25 74 99, .tri 26 130 156, .tri 27 100 127, .tri 28 113 141, .tri 29 115 144, .tri 30 86 116, .tri 31 71 102, .tri 32 126 158, .tri 33 70 103, .tri 34 125 159, .tri 35 69 104, .tri 36 124 160, .tri 37 68 105, .tri 38 123 161, .tri 39 67 106, .tri 40 122 162, .tri 41 66 107, .tri 42 121 163, .tri 43 65 108, .tri 44 120 164, .tri 45 64 109, .tri 46 119 165, .tri 47 63 110, .tri 48 118 166, .tri 49 62 111, .tri 50 117 167, .tri 51 61 112, .tri 52 88 140, .tri 53 90 143, .tri 54 114 168, .tri 55 73 128, .tri 56 101 157, .tri 57 72 129, .tri 58 84 142, .tri 59 87 146, .tri 60 85 145])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 55` (Table 26, V appendix line 7455). -/
theorem caseC_55 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 55 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 55 q h) :=
  c4I (t := 55) (ps := [.tri 6 46 52, .tri 8 45 53, .tri 9 47 56, .tri 10 48 58, .tri 11 44 55, .tri 12 49 61, .tri 13 113 126, .tri 14 43 57, .tri 15 112 127, .tri 16 114 130, .tri 17 42 59, .tri 18 110 128, .tri 19 41 60, .tri 20 109 129, .tri 21 111 132, .tri 22 115 137, .tri 23 108 131, .tri 24 116 140, .tri 25 117 142, .tri 26 107 133, .tri 27 118 145, .tri 28 106 134, .tri 29 119 148, .tri 30 105 135, .tri 31 120 151, .tri 32 104 136, .tri 33 121 154, .tri 34 122 156, .tri 35 103 138, .tri 36 124 160, .tri 37 102 139, .tri 38 123 161, .tri 39 125 164, .tri 40 101 141, .tri 50 93 143, .tri 51 95 146, .tri 54 90 144, .tri 62 85 147, .tri 63 86 149, .tri 64 88 152, .tri 65 97 162, .tri 66 84 150, .tri 67 96 163, .tri 68 87 155, .tri 69 100 169, .tri 70 83 153, .tri 71 99 170, .tri 72 94 166, .tri 73 98 171, .tri 74 91 165, .tri 75 82 157, .tri 76 92 168, .tri 77 81 158, .tri 78 89 167, .tri 79 80 159])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 56` (Table 26, V appendix line 7455). -/
theorem caseC_56 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 56 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 56 q h) :=
  c4J (t := 56) (ps := [.tri 6 145 151, .tri 8 85 93, .tri 9 143 152, .tri 10 84 94, .tri 11 142 153, .tri 12 83 95, .tri 13 141 154, .tri 14 82 96, .tri 15 140 155, .tri 16 81 97, .tri 17 139 156, .tri 18 80 98, .tri 19 138 157, .tri 20 79 99, .tri 21 137 158, .tri 22 78 100, .tri 23 136 159, .tri 24 77 101, .tri 25 135 160, .tri 26 76 102, .tri 27 92 119, .tri 28 133 161, .tri 29 103 132, .tri 30 90 120, .tri 31 118 149, .tri 32 73 105, .tri 33 74 107, .tri 34 130 164, .tri 35 131 166, .tri 36 129 165, .tri 37 71 108, .tri 38 72 110, .tri 39 70 109, .tri 40 127 167, .tri 41 128 169, .tri 42 126 168, .tri 43 68 111, .tri 44 69 113, .tri 45 67 112, .tri 46 124 170, .tri 47 125 172, .tri 48 123 171, .tri 49 65 114, .tri 50 66 116, .tri 51 64 115, .tri 52 121 173, .tri 53 122 175, .tri 54 63 117, .tri 55 89 144, .tri 56 91 147, .tri 57 106 163, .tri 58 104 162, .tri 59 75 134, .tri 60 86 146, .tri 61 87 148, .tri 62 88 150])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 57` (Table 26, V appendix line 7455). -/
theorem caseC_57 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 57 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 57 q h) :=
  c4J (t := 57) (ps := [.tri 6 150 156, .tri 8 91 99, .tri 9 149 158, .tri 10 147 157, .tri 11 89 100, .tri 12 90 102, .tri 13 88 101, .tri 14 145 159, .tri 15 146 161, .tri 16 144 160, .tri 17 86 103, .tri 18 87 105, .tri 19 85 104, .tri 20 142 162, .tri 21 143 164, .tri 22 141 163, .tri 23 83 106, .tri 24 84 108, .tri 25 82 107, .tri 26 139 165, .tri 27 140 167, .tri 28 138 166, .tri 29 80 109, .tri 30 81 111, .tri 31 93 124, .tri 32 78 110, .tri 33 135 168, .tri 34 136 170, .tri 35 134 169, .tri 36 76 112, .tri 37 77 114, .tri 38 75 113, .tri 39 132 171, .tri 40 133 173, .tri 41 131 172, .tri 42 73 115, .tri 43 74 117, .tri 44 72 116, .tri 45 129 174, .tri 46 130 176, .tri 47 128 175, .tri 48 70 118, .tri 49 71 120, .tri 50 98 148, .tri 51 68 119, .tri 52 69 121, .tri 53 125 178, .tri 54 97 151, .tri 55 67 122, .tri 56 96 152, .tri 57 66 123, .tri 58 79 137, .tri 59 94 153, .tri 60 95 155, .tri 61 65 126, .tri 62 92 154, .tri 63 64 127])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 58` (Table 26, V appendix line 7492). -/
theorem caseC_58 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 58 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 58 q h) :=
  c4I (t := 58) (ps := [.tri 6 89 95, .tri 8 149 157, .tri 9 88 97, .tri 10 148 158, .tri 11 87 98, .tri 12 147 159, .tri 13 86 99, .tri 14 146 160, .tri 15 85 100, .tri 16 145 161, .tri 17 84 101, .tri 18 144 162, .tri 19 83 102, .tri 20 143 163, .tri 21 82 103, .tri 22 142 164, .tri 23 81 104, .tri 24 141 165, .tri 25 80 105, .tri 26 140 166, .tri 27 79 106, .tri 28 139 167, .tri 29 107 136, .tri 30 121 151, .tri 31 123 154, .tri 32 92 124, .tri 33 76 109, .tri 34 135 169, .tri 35 75 110, .tri 36 134 170, .tri 37 74 111, .tri 38 133 171, .tri 39 73 112, .tri 40 132 172, .tri 41 72 113, .tri 42 131 173, .tri 43 71 114, .tri 44 130 174, .tri 45 70 115, .tri 46 129 175, .tri 47 69 116, .tri 48 128 176, .tri 49 68 117, .tri 50 127 177, .tri 51 67 118, .tri 52 126 178, .tri 53 66 119, .tri 54 125 179, .tri 55 65 120, .tri 56 94 150, .tri 57 96 153, .tri 58 122 180, .tri 59 78 137, .tri 60 108 168, .tri 61 77 138, .tri 62 90 152, .tri 63 93 156, .tri 64 91 155])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 59` (Table 26, V appendix line 7492). -/
theorem caseC_59 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 59 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 59 q h) :=
  c4I (t := 59) (ps := [.tri 6 89 95, .tri 8 147 155, .tri 9 87 96, .tri 10 146 156, .tri 11 86 97, .tri 12 145 157, .tri 13 85 98, .tri 14 144 158, .tri 15 84 99, .tri 16 143 159, .tri 17 83 100, .tri 18 142 160, .tri 19 82 101, .tri 20 141 161, .tri 21 81 102, .tri 22 140 162, .tri 23 80 103, .tri 24 139 163, .tri 25 79 104, .tri 26 138 164, .tri 27 78 105, .tri 28 137 165, .tri 29 77 106, .tri 30 122 152, .tri 31 136 167, .tri 32 76 108, .tri 33 135 168, .tri 34 75 109, .tri 35 134 169, .tri 36 74 110, .tri 37 133 170, .tri 38 73 111, .tri 39 132 171, .tri 40 72 112, .tri 41 131 172, .tri 42 71 113, .tri 43 130 173, .tri 44 70 114, .tri 45 129 174, .tri 46 69 115, .tri 47 128 175, .tri 48 68 116, .tri 49 127 176, .tri 50 67 117, .tri 51 126 177, .tri 52 66 118, .tri 53 125 178, .tri 54 94 148, .tri 55 124 179, .tri 56 93 149, .tri 57 123 180, .tri 58 92 150, .tri 59 107 166, .tri 60 121 181, .tri 61 90 151, .tri 62 120 182, .tri 63 91 154, .tri 64 119 183, .tri 65 88 153])
    (by decide +kernel) (by decide) h2 hs

/-- Case C4, `t = 60` (Table 26, V appendix line 7492). -/
theorem caseC_60 {n q h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (hs : 3 * 60 + 4 * q + h = (n - 1) / 2 - 6) : Dec n (comp n SC) (shape n 60 q h) :=
  c4J (t := 60) (ps := [.tri 6 155 161, .tri 8 154 162, .tri 9 92 101, .tri 10 90 100, .tri 11 88 99, .tri 12 151 163, .tri 13 152 165, .tri 14 150 164, .tri 15 89 104, .tri 16 87 103, .tri 17 85 102, .tri 18 148 166, .tri 19 149 168, .tri 20 147 167, .tri 21 86 107, .tri 22 84 106, .tri 23 82 105, .tri 24 145 169, .tri 25 146 171, .tri 26 144 170, .tri 27 83 110, .tri 28 80 108, .tri 29 98 127, .tri 30 142 172, .tri 31 109 140, .tri 32 96 128, .tri 33 126 159, .tri 34 141 175, .tri 35 78 113, .tri 36 79 115, .tri 37 77 114, .tri 38 138 176, .tri 39 139 178, .tri 40 137 177, .tri 41 75 116, .tri 42 76 118, .tri 43 74 117, .tri 44 135 179, .tri 45 136 181, .tri 46 134 180, .tri 47 72 119, .tri 48 73 121, .tri 49 71 120, .tri 50 132 182, .tri 51 133 184, .tri 52 131 183, .tri 53 69 122, .tri 54 70 124, .tri 55 68 123, .tri 56 129 185, .tri 57 130 187, .tri 58 95 153, .tri 59 66 125, .tri 60 97 157, .tri 61 112 173, .tri 62 81 143, .tri 63 111 174, .tri 64 94 158, .tri 65 91 156, .tri 67 93 160])
    (by decide +kernel) (by decide) h2 hs

end KS34
end Alspach
