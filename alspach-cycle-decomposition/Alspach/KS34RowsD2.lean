module

public import Alspach.KS34Cert

@[expose] public section

/-! # KS34: certified rows, case D2 (generated from V's tables)

53 rows `Dec n (comp n S) (shape n t q h)`, `S = {1, 2, 3, 4, 5, 6, 7}`, each by `dec_of_row` and
`decide +kernel` on the row certificate. `rowsD2_dec` dispatches on `(n, t, q, h)`. -/

namespace Alspach
namespace KS34

theorem memD2 (x : ℕ) : x ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) ↔ x ∈ [1, 2, 3, 4, 5, 6, 7] := by simp

/-- base row D2, n = 37, t = 3, q = 0, h = 2. -/
theorem rowD_37_3_0 : Dec 37 (comp 37 {1, 2, 3, 4, 5, 6, 7}) (shape 37 3 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 13 15,
      .tri 11 12 14,
      .pair 16 17])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 38, t = 3, q = 0, h = 2. -/
theorem rowD_38_3_0 : Dec 38 (comp 38 {1, 2, 3, 4, 5, 6, 7}) (shape 38 3 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 13 16,
      .tri 11 12 15,
      .pair 14 17])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 39, t = 3, q = 0, h = 3. -/
theorem rowD_39_3_0 : Dec 39 (comp 39 {1, 2, 3, 4, 5, 6, 7}) (shape 39 3 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 13 17,
      .tri 11 12 16,
      .pair 14 15,
      .unit 19])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 40, t = 3, q = 0, h = 3. -/
theorem rowD_40_3_0 : Dec 40 (comp 40 {1, 2, 3, 4, 5, 6, 7}) (shape 40 3 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 19,
      .tri 11 13 16,
      .pair 14 15,
      .unit 17])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 41, t = 3, q = 0, h = 4. -/
theorem rowD_41_3_0 : Dec 41 (comp 41 {1, 2, 3, 4, 5, 6, 7}) (shape 41 3 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .tri 12 13 16,
      .pair 14 15,
      .pair 17 19])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 42, t = 3, q = 0, h = 4. -/
theorem rowD_42_3_0 : Dec 42 (comp 42 {1, 2, 3, 4, 5, 6, 7}) (shape 42 3 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .tri 12 13 17,
      .pair 14 15,
      .pair 16 19])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 43, t = 3, q = 0, h = 5. -/
theorem rowD_43_3_0 : Dec 43 (comp 43 {1, 2, 3, 4, 5, 6, 7}) (shape 43 3 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .tri 12 14 17,
      .pair 13 15,
      .pair 16 19,
      .unit 21])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 44, t = 3, q = 0, h = 5. -/
theorem rowD_44_3_0 : Dec 44 (comp 44 {1, 2, 3, 4, 5, 6, 7}) (shape 44 3 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .tri 13 14 17,
      .pair 12 15,
      .pair 16 19,
      .unit 21])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 43, t = 4, q = 0, h = 2. -/
theorem rowD_43_4_0 : Dec 43 (comp 43 {1, 2, 3, 4, 5, 6, 7}) (shape 43 4 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 21,
      .tri 11 15 17,
      .tri 13 14 16,
      .pair 19 20])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 44, t = 4, q = 0, h = 2. -/
theorem rowD_44_4_0 : Dec 44 (comp 44 {1, 2, 3, 4, 5, 6, 7}) (shape 44 4 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 21,
      .tri 11 14 19,
      .tri 13 15 16,
      .pair 17 20])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 45, t = 4, q = 0, h = 3. -/
theorem rowD_45_4_0 : Dec 45 (comp 45 {1, 2, 3, 4, 5, 6, 7}) (shape 45 4 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 21,
      .tri 11 14 20,
      .tri 13 15 17,
      .pair 16 19,
      .unit 22])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 46, t = 4, q = 0, h = 3. -/
theorem rowD_46_4_0 : Dec 46 (comp 46 {1, 2, 3, 4, 5, 6, 7}) (shape 46 4 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 21,
      .tri 11 15 20,
      .tri 13 14 19,
      .pair 16 17])
    (pm := .prism 22) (by decide +kernel)

/-- base row D2, n = 47, t = 4, q = 0, h = 4. -/
theorem rowD_47_4_0 : Dec 47 (comp 47 {1, 2, 3, 4, 5, 6, 7}) (shape 47 4 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 21,
      .tri 11 14 22,
      .tri 13 15 19,
      .pair 16 17,
      .pair 20 23])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 48, t = 4, q = 0, h = 4. -/
theorem rowD_48_4_0 : Dec 48 (comp 48 {1, 2, 3, 4, 5, 6, 7}) (shape 48 4 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 21,
      .tri 11 14 23,
      .tri 13 15 20,
      .pair 16 17,
      .pair 19 22])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 49, t = 4, q = 0, h = 5. -/
theorem rowD_49_4_0 : Dec 49 (comp 49 {1, 2, 3, 4, 5, 6, 7}) (shape 49 4 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 21,
      .tri 11 15 23,
      .tri 13 14 22,
      .pair 16 17,
      .pair 19 20,
      .unit 24])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 50, t = 4, q = 0, h = 5. -/
theorem rowD_50_4_0 : Dec 50 (comp 50 {1, 2, 3, 4, 5, 6, 7}) (shape 50 4 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 10 18,
      .tri 9 12 21,
      .tri 11 17 22,
      .tri 13 14 23,
      .pair 15 16,
      .pair 19 20])
    (pm := .prism 24) (by decide +kernel)

/-- base row D2, n = 49, t = 5, q = 0, h = 2. -/
theorem rowD_49_5_0 : Dec 49 (comp 49 {1, 2, 3, 4, 5, 6, 7}) (shape 49 5 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 12 20,
      .tri 9 14 23,
      .tri 10 11 21,
      .tri 13 17 19,
      .tri 15 16 18,
      .pair 22 24])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 50, t = 5, q = 0, h = 2. -/
theorem rowD_50_5_0 : Dec 50 (comp 50 {1, 2, 3, 4, 5, 6, 7}) (shape 50 5 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 13 18 19,
      .tri 14 15 21,
      .pair 17 23])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 51, t = 5, q = 0, h = 3. -/
theorem rowD_51_5_0 : Dec 51 (comp 51 {1, 2, 3, 4, 5, 6, 7}) (shape 51 5 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 13 15 23,
      .tri 14 18 19,
      .pair 17 21,
      .unit 25])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 52, t = 5, q = 0, h = 3. -/
theorem rowD_52_5_0 : Dec 52 (comp 52 {1, 2, 3, 4, 5, 6, 7}) (shape 52 5 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 13 14 25,
      .tri 15 18 19,
      .pair 17 21,
      .unit 23])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 53, t = 5, q = 0, h = 4. -/
theorem rowD_53_5_0 : Dec 53 (comp 53 {1, 2, 3, 4, 5, 6, 7}) (shape 53 5 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 13 15 25,
      .tri 14 18 21,
      .pair 17 19,
      .pair 23 26])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 54, t = 5, q = 0, h = 4. -/
theorem rowD_54_5_0 : Dec 54 (comp 54 {1, 2, 3, 4, 5, 6, 7}) (shape 54 5 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 13 18 23,
      .tri 14 15 25,
      .pair 17 19,
      .pair 21 26])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 55, t = 5, q = 0, h = 5. -/
theorem rowD_55_5_0 : Dec 55 (comp 55 {1, 2, 3, 4, 5, 6, 7}) (shape 55 5 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 13 17 25,
      .tri 14 18 23,
      .pair 15 19,
      .pair 21 26,
      .unit 27])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 56, t = 5, q = 0, h = 5. -/
theorem rowD_56_5_0 : Dec 56 (comp 56 {1, 2, 3, 4, 5, 6, 7}) (shape 56 5 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 13 17 26,
      .tri 14 19 23,
      .pair 15 18,
      .pair 21 25,
      .unit 27])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 55, t = 6, q = 0, h = 2. -/
theorem rowD_55_6_0 : Dec 55 (comp 55 {1, 2, 3, 4, 5, 6, 7}) (shape 55 6 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 21 26,
      .tri 10 20 25,
      .tri 12 19 24,
      .tri 13 15 27,
      .tri 14 18 23,
      .tri 16 17 22,
      .pair 9 11])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 56, t = 6, q = 0, h = 2. -/
theorem rowD_56_6_0 : Dec 56 (comp 56 {1, 2, 3, 4, 5, 6, 7}) (shape 56 6 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 9 17,
      .tri 10 19 27,
      .tri 11 22 23,
      .tri 12 20 24,
      .tri 13 18 25,
      .tri 14 16 26,
      .pair 15 21])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 57, t = 6, q = 0, h = 3. -/
theorem rowD_57_6_0 : Dec 57 (comp 57 {1, 2, 3, 4, 5, 6, 7}) (shape 57 6 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 15 23,
      .tri 9 16 25,
      .tri 10 17 27,
      .tri 11 13 24,
      .tri 12 14 26,
      .tri 18 19 20,
      .pair 21 22,
      .unit 28])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 58, t = 6, q = 0, h = 3. -/
theorem rowD_58_6_0 : Dec 58 (comp 58 {1, 2, 3, 4, 5, 6, 7}) (shape 58 6 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 15 23,
      .tri 9 16 25,
      .tri 10 18 28,
      .tri 11 13 24,
      .tri 12 14 26,
      .tri 17 19 22,
      .pair 20 21,
      .unit 27])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 59, t = 6, q = 0, h = 4. -/
theorem rowD_59_6_0 : Dec 59 (comp 59 {1, 2, 3, 4, 5, 6, 7}) (shape 59 6 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 15 23,
      .tri 9 16 25,
      .tri 10 18 28,
      .tri 11 13 24,
      .tri 12 14 26,
      .tri 17 20 22,
      .pair 19 21,
      .pair 27 29])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 60, t = 6, q = 0, h = 4. -/
theorem rowD_60_6_0 : Dec 60 (comp 60 {1, 2, 3, 4, 5, 6, 7}) (shape 60 6 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 15 23,
      .tri 9 16 25,
      .tri 10 18 28,
      .tri 11 13 24,
      .tri 12 14 26,
      .tri 17 21 22,
      .pair 19 20,
      .pair 27 29])
    (pm := .half) (by decide +kernel)

/-- base row D2, n = 61, t = 6, q = 0, h = 5. -/
theorem rowD_61_6_0 : Dec 61 (comp 61 {1, 2, 3, 4, 5, 6, 7}) (shape 61 6 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 15 23,
      .tri 9 16 25,
      .tri 10 18 28,
      .tri 11 13 24,
      .tri 12 14 26,
      .tri 19 20 22,
      .pair 17 21,
      .pair 27 29,
      .unit 30])
    (pm := .none) (by decide +kernel)

/-- base row D2, n = 62, t = 6, q = 0, h = 5. -/
theorem rowD_62_6_0 : Dec 62 (comp 62 {1, 2, 3, 4, 5, 6, 7}) (shape 62 6 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 15 23,
      .tri 9 16 25,
      .tri 10 18 28,
      .tri 11 13 24,
      .tri 12 14 26,
      .tri 19 21 22,
      .pair 17 20,
      .unit 27,
      .pair 29 30])
    (pm := .half) (by decide +kernel)

/-- base row D3, n = 61, t = 7, q = 0, h = 2. -/
theorem rowD_61_7_0 : Dec 61 (comp 61 {1, 2, 3, 4, 5, 6, 7}) (shape 61 7 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 18 26,
      .tri 9 19 28,
      .tri 10 20 30,
      .tri 11 16 27,
      .tri 12 13 25,
      .tri 14 15 29,
      .tri 17 21 23,
      .pair 22 24])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 62, t = 7, q = 0, h = 2. -/
theorem rowD_62_7_0 : Dec 62 (comp 62 {1, 2, 3, 4, 5, 6, 7}) (shape 62 7 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 18 26,
      .tri 9 19 28,
      .tri 10 20 30,
      .tri 11 16 27,
      .tri 12 13 25,
      .tri 14 15 29,
      .tri 17 22 23,
      .pair 21 24])
    (pm := .half) (by decide +kernel)

/-- base row D3, n = 63, t = 7, q = 0, h = 3. -/
theorem rowD_63_7_0 : Dec 63 (comp 63 {1, 2, 3, 4, 5, 6, 7}) (shape 63 7 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 18 26,
      .tri 9 19 28,
      .tri 10 20 30,
      .tri 11 16 27,
      .tri 12 13 25,
      .tri 14 15 29,
      .tri 17 22 24,
      .pair 21 23,
      .unit 31])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 64, t = 7, q = 0, h = 3. -/
theorem rowD_64_7_0 : Dec 64 (comp 64 {1, 2, 3, 4, 5, 6, 7}) (shape 64 7 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 18 26,
      .tri 9 19 28,
      .tri 10 20 30,
      .tri 11 16 27,
      .tri 12 13 25,
      .tri 14 15 29,
      .tri 17 23 24,
      .pair 21 22,
      .unit 31])
    (pm := .half) (by decide +kernel)

/-- base row D3, n = 67, t = 8, q = 0, h = 2. -/
theorem rowD_67_8_0 : Dec 67 (comp 67 {1, 2, 3, 4, 5, 6, 7}) (shape 67 8 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 18 26,
      .tri 9 20 29,
      .tri 10 21 31,
      .tri 11 22 33,
      .tri 12 16 28,
      .tri 13 14 27,
      .tri 15 17 32,
      .tri 19 23 25,
      .pair 24 30])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 68, t = 8, q = 0, h = 2. -/
theorem rowD_68_8_0 : Dec 68 (comp 68 {1, 2, 3, 4, 5, 6, 7}) (shape 68 8 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 18 26,
      .tri 9 20 29,
      .tri 10 21 31,
      .tri 11 22 33,
      .tri 12 16 28,
      .tri 13 14 27,
      .tri 15 17 32,
      .tri 19 24 25,
      .pair 23 30])
    (pm := .half) (by decide +kernel)

/-- base row D3, n = 69, t = 8, q = 0, h = 3. -/
theorem rowD_69_8_0 : Dec 69 (comp 69 {1, 2, 3, 4, 5, 6, 7}) (shape 69 8 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 18 26,
      .tri 9 20 29,
      .tri 10 21 31,
      .tri 11 25 33,
      .tri 12 16 28,
      .tri 13 14 27,
      .tri 15 17 32,
      .tri 22 23 24,
      .pair 19 30,
      .unit 34])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 70, t = 8, q = 0, h = 3. -/
theorem rowD_70_8_0 : Dec 70 (comp 70 {1, 2, 3, 4, 5, 6, 7}) (shape 70 8 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 18 26,
      .tri 9 19 28,
      .tri 10 20 30,
      .tri 11 21 32,
      .tri 12 15 27,
      .tri 13 16 29,
      .tri 14 17 31,
      .tri 22 23 25,
      .unit 33])
    (pm := .c5r 24 34) (by decide +kernel)

/-- base row D3, n = 73, t = 9, q = 0, h = 2. -/
theorem rowD_73_9_0 : Dec 73 (comp 73 {1, 2, 3, 4, 5, 6, 7}) (shape 73 9 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 20 28,
      .tri 9 21 30,
      .tri 10 23 33,
      .tri 11 24 35,
      .tri 12 15 27,
      .tri 13 19 32,
      .tri 14 17 31,
      .tri 16 18 34,
      .tri 22 25 26,
      .pair 29 36])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 74, t = 9, q = 0, h = 2. -/
theorem rowD_74_9_0 : Dec 74 (comp 74 {1, 2, 3, 4, 5, 6, 7}) (shape 74 9 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 24 32,
      .tri 9 22 31,
      .tri 10 19 29,
      .tri 11 16 27,
      .tri 12 21 33,
      .tri 13 15 28,
      .tri 14 20 34,
      .tri 17 18 35,
      .tri 23 25 26])
    (pm := .c5r 30 36) (by decide +kernel)

/-- base row D3, n = 75, t = 9, q = 0, h = 3. -/
theorem rowD_75_9_0 : Dec 75 (comp 75 {1, 2, 3, 4, 5, 6, 7}) (shape 75 9 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 21 29,
      .tri 9 22 31,
      .tri 10 23 33,
      .tri 11 24 35,
      .tri 12 25 37,
      .tri 13 17 30,
      .tri 14 18 32,
      .tri 15 19 34,
      .tri 16 20 36,
      .pair 26 27,
      .unit 28])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 76, t = 9, q = 0, h = 3. -/
theorem rowD_76_9_0 : Dec 76 (comp 76 {1, 2, 3, 4, 5, 6, 7}) (shape 76 9 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 20 28,
      .tri 9 21 30,
      .tri 10 23 33,
      .tri 11 24 35,
      .tri 12 15 27,
      .tri 13 19 32,
      .tri 14 17 31,
      .tri 16 18 34,
      .tri 22 25 29,
      .dean 37 26 36])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 77, t = 9, q = 0, h = 4. -/
theorem rowD_77_9_0 : Dec 77 (comp 77 {1, 2, 3, 4, 5, 6, 7}) (shape 77 9 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 20 28,
      .tri 9 21 30,
      .tri 10 25 35,
      .tri 11 18 29,
      .tri 12 19 31,
      .tri 13 24 37,
      .tri 14 22 36,
      .tri 15 17 32,
      .tri 16 23 38,
      .quadH 26 27 33 34])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 78, t = 9, q = 0, h = 4. -/
theorem rowD_78_9_0 : Dec 78 (comp 78 {1, 2, 3, 4, 5, 6, 7}) (shape 78 9 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 21 29,
      .tri 9 22 31,
      .tri 10 23 33,
      .tri 11 24 35,
      .tri 12 25 37,
      .tri 13 17 30,
      .tri 14 18 32,
      .tri 15 19 34,
      .tri 16 20 36,
      .pair 26 27])
    (pm := .c5r 28 38) (by decide +kernel)

/-- base row D3, n = 80, t = 9, q = 0, h = 5. -/
theorem rowD_80_9_0 : Dec 80 (comp 80 {1, 2, 3, 4, 5, 6, 7}) (shape 80 9 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 21 29,
      .tri 9 22 31,
      .tri 10 23 33,
      .tri 11 24 35,
      .tri 12 25 37,
      .tri 13 17 30,
      .tri 14 18 32,
      .tri 15 19 34,
      .tri 16 20 36,
      .pair 26 27,
      .dean 39 28 38])
    (pm := .half) (by decide +kernel)

/-- base row D3, n = 79, t = 10, q = 0, h = 2. -/
theorem rowD_79_10_0 : Dec 79 (comp 79 {1, 2, 3, 4, 5, 6, 7}) (shape 79 10 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 21 29,
      .tri 9 22 31,
      .tri 10 23 33,
      .tri 11 26 37,
      .tri 12 20 32,
      .tri 13 25 38,
      .tri 14 16 30,
      .tri 15 19 34,
      .tri 17 18 35,
      .tri 24 27 28,
      .pair 36 39])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 80, t = 10, q = 0, h = 2. -/
theorem rowD_80_10_0 : Dec 80 (comp 80 {1, 2, 3, 4, 5, 6, 7}) (shape 80 10 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 21 29,
      .tri 9 22 31,
      .tri 10 23 33,
      .tri 11 24 35,
      .tri 12 26 38,
      .tri 13 17 30,
      .tri 14 18 32,
      .tri 15 19 34,
      .tri 16 20 36,
      .tri 25 27 28,
      .pair 37 39])
    (pm := .half) (by decide +kernel)

/-- base row D3, n = 81, t = 10, q = 0, h = 3. -/
theorem rowD_81_10_0 : Dec 81 (comp 81 {1, 2, 3, 4, 5, 6, 7}) (shape 81 10 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 13 21,
      .tri 9 29 38,
      .tri 10 20 30,
      .tri 12 24 36,
      .tri 14 33 34,
      .tri 15 27 39,
      .tri 17 18 35,
      .tri 19 25 37,
      .tri 22 28 31,
      .tri 23 26 32,
      .unit 11,
      .unit 16,
      .unit 40])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 82, t = 10, q = 0, h = 3. -/
theorem rowD_82_10_0 : Dec 82 (comp 82 {1, 2, 3, 4, 5, 6, 7}) (shape 82 10 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 22 30,
      .tri 9 23 32,
      .tri 10 24 34,
      .tri 11 25 36,
      .tri 12 26 38,
      .tri 13 27 40,
      .tri 14 19 33,
      .tri 15 16 31,
      .tri 17 20 37,
      .tri 18 21 39,
      .pair 28 29,
      .unit 35])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 83, t = 10, q = 0, h = 4. -/
theorem rowD_83_10_0 : Dec 83 (comp 83 {1, 2, 3, 4, 5, 6, 7}) (shape 83 10 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 22 30,
      .tri 9 23 32,
      .tri 10 24 34,
      .tri 11 25 36,
      .tri 12 21 33,
      .tri 13 18 31,
      .tri 14 26 40,
      .tri 15 27 41,
      .tri 16 19 35,
      .tri 17 20 37,
      .quadH 28 29 38 39])
    (pm := .none) (by decide +kernel)

/-- base row D3, n = 84, t = 10, q = 0, h = 4. -/
theorem rowD_84_10_0 : Dec 84 (comp 84 {1, 2, 3, 4, 5, 6, 7}) (shape 84 10 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD2)
    (ps := [.tri 8 22 30,
      .tri 9 23 32,
      .tri 10 24 34,
      .tri 11 25 36,
      .tri 12 26 38,
      .tri 13 27 40,
      .tri 14 19 33,
      .tri 15 16 31,
      .tri 17 20 37,
      .tri 18 21 39,
      .pair 28 29,
      .pair 35 41])
    (pm := .half) (by decide +kernel)

/-- The `(n, t, q, h)` of the case-D2 rows. -/
def rowsD2 : List (ℕ × ℕ × ℕ × ℕ) := [(37, 3, 0, 2), (38, 3, 0, 2), (39, 3, 0, 3), (40, 3, 0, 3), (41, 3, 0, 4), (42, 3, 0, 4), (43, 3, 0, 5), (44, 3, 0, 5), (43, 4, 0, 2), (44, 4, 0, 2), (45, 4, 0, 3), (46, 4, 0, 3), (47, 4, 0, 4), (48, 4, 0, 4), (49, 4, 0, 5), (50, 4, 0, 5), (49, 5, 0, 2), (50, 5, 0, 2), (51, 5, 0, 3), (52, 5, 0, 3), (53, 5, 0, 4), (54, 5, 0, 4), (55, 5, 0, 5), (56, 5, 0, 5), (55, 6, 0, 2), (56, 6, 0, 2), (57, 6, 0, 3), (58, 6, 0, 3), (59, 6, 0, 4), (60, 6, 0, 4), (61, 6, 0, 5), (62, 6, 0, 5), (61, 7, 0, 2), (62, 7, 0, 2), (63, 7, 0, 3), (64, 7, 0, 3), (67, 8, 0, 2), (68, 8, 0, 2), (69, 8, 0, 3), (70, 8, 0, 3), (73, 9, 0, 2), (74, 9, 0, 2), (75, 9, 0, 3), (76, 9, 0, 3), (77, 9, 0, 4), (78, 9, 0, 4), (80, 9, 0, 5), (79, 10, 0, 2), (80, 10, 0, 2), (81, 10, 0, 3), (82, 10, 0, 3), (83, 10, 0, 4), (84, 10, 0, 4)]

theorem rowsD2_dec {n t q h : ℕ} [NeZero n] (hm : (n, t, q, h) ∈ rowsD2) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  simp only [rowsD2, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [rowD_37_3_0, rowD_38_3_0, rowD_39_3_0, rowD_40_3_0, rowD_41_3_0, rowD_42_3_0, rowD_43_3_0, rowD_44_3_0, rowD_43_4_0, rowD_44_4_0, rowD_45_4_0, rowD_46_4_0, rowD_47_4_0, rowD_48_4_0, rowD_49_4_0, rowD_50_4_0, rowD_49_5_0, rowD_50_5_0, rowD_51_5_0, rowD_52_5_0, rowD_53_5_0, rowD_54_5_0, rowD_55_5_0, rowD_56_5_0, rowD_55_6_0, rowD_56_6_0, rowD_57_6_0, rowD_58_6_0, rowD_59_6_0, rowD_60_6_0, rowD_61_6_0, rowD_62_6_0, rowD_61_7_0, rowD_62_7_0, rowD_63_7_0, rowD_64_7_0, rowD_67_8_0, rowD_68_8_0, rowD_69_8_0, rowD_70_8_0, rowD_73_9_0, rowD_74_9_0, rowD_75_9_0, rowD_76_9_0, rowD_77_9_0, rowD_78_9_0, rowD_80_9_0, rowD_79_10_0, rowD_80_10_0, rowD_81_10_0, rowD_82_10_0, rowD_83_10_0, rowD_84_10_0]

end KS34
end Alspach
