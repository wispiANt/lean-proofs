module

public import Alspach.KS34Cert

@[expose] public section

/-! # KS34: certified rows, case C (generated from V's tables)

51 rows `Dec n (comp n S) (shape n t q h)`, `S = {1, 2, 3, 4, 5, 7}`, each by `dec_of_row` and
`decide +kernel` on the row certificate. `rowsC_dec` dispatches on `(n, t, q, h)`. -/

namespace Alspach
namespace KS34

theorem memC (x : ℕ) : x ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ) ↔ x ∈ [1, 2, 3, 4, 5, 7] := by simp

/-- base row C1, n = 23, t = 1, q = 0, h = 2. -/
theorem rowC_23_1_0 : Dec 23 (comp 23 {1, 2, 3, 4, 5, 7}) (shape 23 1 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 9,
      .pair 10 11])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 24, t = 1, q = 0, h = 2. -/
theorem rowC_24_1_0 : Dec 24 (comp 24 {1, 2, 3, 4, 5, 7}) (shape 24 1 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 10,
      .pair 9 11])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 25, t = 1, q = 0, h = 3. -/
theorem rowC_25_1_0 : Dec 25 (comp 25 {1, 2, 3, 4, 5, 7}) (shape 25 1 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 11,
      .pair 9 10,
      .unit 12])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 26, t = 1, q = 0, h = 3. -/
theorem rowC_26_1_0 : Dec 26 (comp 26 {1, 2, 3, 4, 5, 7}) (shape 26 1 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 12,
      .pair 9 10,
      .unit 11])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 27, t = 1, q = 0, h = 4. -/
theorem rowC_27_1_0 : Dec 27 (comp 27 {1, 2, 3, 4, 5, 7}) (shape 27 1 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 13,
      .pair 9 10,
      .pair 11 12])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 28, t = 1, q = 0, h = 4. -/
theorem rowC_28_1_0 : Dec 28 (comp 28 {1, 2, 3, 4, 5, 7}) (shape 28 1 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 10 12,
      .pair 8 9,
      .pair 11 13])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 29, t = 2, q = 0, h = 2. -/
theorem rowC_29_2_0 : Dec 29 (comp 29 {1, 2, 3, 4, 5, 7}) (shape 29 2 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 9 14,
      .tri 8 10 11,
      .pair 12 13])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 30, t = 2, q = 0, h = 2. -/
theorem rowC_30_2_0 : Dec 30 (comp 30 {1, 2, 3, 4, 5, 7}) (shape 30 2 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 9 10 11,
      .pair 12 13])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 31, t = 2, q = 0, h = 3. -/
theorem rowC_31_2_0 : Dec 31 (comp 31 {1, 2, 3, 4, 5, 7}) (shape 31 2 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 9 10 12,
      .pair 11 13,
      .unit 15])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 32, t = 2, q = 0, h = 3. -/
theorem rowC_32_2_0 : Dec 32 (comp 32 {1, 2, 3, 4, 5, 7}) (shape 32 2 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 9 10 13,
      .pair 11 12,
      .unit 15])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 33, t = 2, q = 0, h = 4. -/
theorem rowC_33_2_0 : Dec 33 (comp 33 {1, 2, 3, 4, 5, 7}) (shape 33 2 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 10 11 12,
      .pair 9 16,
      .pair 13 15])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 34, t = 2, q = 0, h = 4. -/
theorem rowC_34_2_0 : Dec 34 (comp 34 {1, 2, 3, 4, 5, 7}) (shape 34 2 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 10 11 13,
      .pair 9 12,
      .pair 15 16])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 35, t = 2, q = 0, h = 5. -/
theorem rowC_35_2_0 : Dec 35 (comp 35 {1, 2, 3, 4, 5, 7}) (shape 35 2 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 10 12 13,
      .pair 9 11,
      .pair 15 16,
      .unit 17])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 36, t = 2, q = 0, h = 5. -/
theorem rowC_36_2_0 : Dec 36 (comp 36 {1, 2, 3, 4, 5, 7}) (shape 36 2 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 11 12 13,
      .pair 9 10,
      .pair 15 16,
      .unit 17])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 35, t = 3, q = 0, h = 2. -/
theorem rowC_35_3_0 : Dec 35 (comp 35 {1, 2, 3, 4, 5, 7}) (shape 35 3 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 9 11 15,
      .tri 10 12 13,
      .pair 16 17])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 36, t = 3, q = 0, h = 2. -/
theorem rowC_36_3_0 : Dec 36 (comp 36 {1, 2, 3, 4, 5, 7}) (shape 36 3 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 9 10 17,
      .tri 11 12 13,
      .pair 15 16])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 37, t = 3, q = 0, h = 3. -/
theorem rowC_37_3_0 : Dec 37 (comp 37 {1, 2, 3, 4, 5, 7}) (shape 37 3 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 9 11 17,
      .tri 10 12 15,
      .pair 13 16,
      .unit 18])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 38, t = 3, q = 0, h = 3. -/
theorem rowC_38_3_0 : Dec 38 (comp 38 {1, 2, 3, 4, 5, 7}) (shape 38 3 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 9 15,
      .tri 8 10 18,
      .tri 11 13 14,
      .unit 17])
    (pm := .c5r 12 16) (by decide +kernel)

/-- base row C2, n = 39, t = 3, q = 0, h = 4. -/
theorem rowC_39_3_0 : Dec 39 (comp 39 {1, 2, 3, 4, 5, 7}) (shape 39 3 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 9 15,
      .tri 8 10 18,
      .tri 12 13 14,
      .pair 11 16,
      .pair 17 19])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 40, t = 3, q = 0, h = 4. -/
theorem rowC_40_3_0 : Dec 40 (comp 40 {1, 2, 3, 4, 5, 7}) (shape 40 3 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 9 15,
      .tri 8 10 18,
      .tri 11 13 16,
      .pair 12 17,
      .pair 14 19])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 41, t = 3, q = 0, h = 5. -/
theorem rowC_41_3_0 : Dec 41 (comp 41 {1, 2, 3, 4, 5, 7}) (shape 41 3 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 9 15,
      .tri 8 10 18,
      .tri 12 13 16,
      .pair 11 14,
      .pair 17 19,
      .unit 20])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 42, t = 3, q = 0, h = 5. -/
theorem rowC_42_3_0 : Dec 42 (comp 42 {1, 2, 3, 4, 5, 7}) (shape 42 3 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 9 15,
      .tri 8 10 18,
      .tri 12 14 16,
      .pair 11 13,
      .unit 17,
      .pair 19 20])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 41, t = 4, q = 0, h = 2. -/
theorem rowC_41_4_0 : Dec 41 (comp 41 {1, 2, 3, 4, 5, 7}) (shape 41 4 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 9 15 17,
      .tri 10 11 20,
      .tri 12 13 16,
      .pair 18 19])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 42, t = 4, q = 0, h = 2. -/
theorem rowC_42_4_0 : Dec 42 (comp 42 {1, 2, 3, 4, 5, 7}) (shape 42 4 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 8 14,
      .tri 9 16 17,
      .tri 10 12 20,
      .tri 11 13 18,
      .pair 15 19])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 43, t = 4, q = 0, h = 3. -/
theorem rowC_43_4_0 : Dec 43 (comp 43 {1, 2, 3, 4, 5, 7}) (shape 43 4 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 11 17,
      .tri 8 12 20,
      .tri 9 10 19,
      .tri 13 14 16,
      .pair 15 18,
      .unit 21])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 44, t = 4, q = 0, h = 3. -/
theorem rowC_44_4_0 : Dec 44 (comp 44 {1, 2, 3, 4, 5, 7}) (shape 44 4 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 10 16,
      .tri 8 13 21,
      .tri 9 11 20,
      .tri 12 14 18,
      .pair 15 17,
      .unit 19])
    (pm := .half) (by decide +kernel)

/-- base row C2, n = 45, t = 4, q = 0, h = 4. -/
theorem rowC_45_4_0 : Dec 45 (comp 45 {1, 2, 3, 4, 5, 7}) (shape 45 4 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 11 17,
      .tri 8 12 20,
      .tri 9 10 19,
      .tri 13 14 18,
      .pair 15 16,
      .pair 21 22])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 46, t = 4, q = 0, h = 4. -/
theorem rowC_46_4_0 : Dec 46 (comp 46 {1, 2, 3, 4, 5, 7}) (shape 46 4 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 11 17,
      .tri 8 12 20,
      .tri 9 10 19,
      .tri 13 15 18,
      .pair 21 22])
    (pm := .c5r 14 16) (by decide +kernel)

/-- base row C2, n = 47, t = 4, q = 0, h = 5. -/
theorem rowC_47_4_0 : Dec 47 (comp 47 {1, 2, 3, 4, 5, 7}) (shape 47 4 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 11 17,
      .tri 8 12 20,
      .tri 9 10 19,
      .tri 13 16 18,
      .pair 14 15,
      .pair 21 22,
      .unit 23])
    (pm := .none) (by decide +kernel)

/-- base row C2, n = 48, t = 4, q = 0, h = 5. -/
theorem rowC_48_4_0 : Dec 48 (comp 48 {1, 2, 3, 4, 5, 7}) (shape 48 4 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 11 17,
      .tri 8 12 20,
      .tri 9 10 19,
      .tri 14 16 18,
      .pair 13 15,
      .pair 21 22,
      .unit 23])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 47, t = 5, q = 0, h = 2. -/
theorem rowC_47_5_0 : Dec 47 (comp 47 {1, 2, 3, 4, 5, 7}) (shape 47 5 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 13 19,
      .tri 8 15 23,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 14 16 17,
      .pair 18 21])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 48, t = 5, q = 0, h = 2. -/
theorem rowC_48_5_0 : Dec 48 (comp 48 {1, 2, 3, 4, 5, 7}) (shape 48 5 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 13 19,
      .tri 8 15 23,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 14 16 18,
      .pair 17 21])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 49, t = 5, q = 0, h = 3. -/
theorem rowC_49_5_0 : Dec 49 (comp 49 {1, 2, 3, 4, 5, 7}) (shape 49 5 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 13 19,
      .tri 8 15 23,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 14 17 18,
      .pair 16 21,
      .unit 24])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 50, t = 5, q = 0, h = 3. -/
theorem rowC_50_5_0 : Dec 50 (comp 50 {1, 2, 3, 4, 5, 7}) (shape 50 5 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 13 19,
      .tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 15 17 18,
      .pair 14 21,
      .unit 23])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 51, t = 5, q = 0, h = 4. -/
theorem rowC_51_5_0 : Dec 51 (comp 51 {1, 2, 3, 4, 5, 7}) (shape 51 5 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 14 20,
      .tri 8 15 23,
      .tri 9 17 25,
      .tri 10 12 22,
      .tri 11 13 24,
      .quadH 16 18 19 21])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 52, t = 5, q = 0, h = 4. -/
theorem rowC_52_5_0 : Dec 52 (comp 52 {1, 2, 3, 4, 5, 7}) (shape 52 5 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 13 19,
      .tri 8 16 24,
      .tri 9 11 20,
      .tri 10 12 22,
      .tri 14 17 21,
      .pair 15 18,
      .pair 23 25])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 53, t = 6, q = 0, h = 2. -/
theorem rowC_53_6_0 : Dec 53 (comp 53 {1, 2, 3, 4, 5, 7}) (shape 53 6 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 15 21,
      .tri 8 17 25,
      .tri 9 13 22,
      .tri 10 14 24,
      .tri 11 12 23,
      .tri 16 18 19,
      .pair 20 26])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 54, t = 6, q = 0, h = 2. -/
theorem rowC_54_6_0 : Dec 54 (comp 54 {1, 2, 3, 4, 5, 7}) (shape 54 6 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 15 21,
      .tri 8 17 25,
      .tri 9 13 22,
      .tri 10 14 24,
      .tri 11 12 23,
      .tri 16 18 20,
      .pair 19 26])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 55, t = 6, q = 0, h = 3. -/
theorem rowC_55_6_0 : Dec 55 (comp 55 {1, 2, 3, 4, 5, 7}) (shape 55 6 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 15 21,
      .tri 8 17 25,
      .tri 9 13 22,
      .tri 10 14 24,
      .tri 11 12 23,
      .tri 16 19 20,
      .pair 18 26,
      .unit 27])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 56, t = 6, q = 0, h = 3. -/
theorem rowC_56_6_0 : Dec 56 (comp 56 {1, 2, 3, 4, 5, 7}) (shape 56 6 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 15 21,
      .tri 8 18 26,
      .tri 9 13 22,
      .tri 10 14 24,
      .tri 11 12 23,
      .tri 17 19 20,
      .pair 16 25,
      .unit 27])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 59, t = 7, q = 0, h = 2. -/
theorem rowC_59_7_0 : Dec 59 (comp 59 {1, 2, 3, 4, 5, 7}) (shape 59 7 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 16 22,
      .tri 8 15 23,
      .tri 9 19 28,
      .tri 10 17 27,
      .tri 11 13 24,
      .tri 12 14 26,
      .tri 18 20 21,
      .pair 25 29])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 60, t = 7, q = 0, h = 2. -/
theorem rowC_60_7_0 : Dec 60 (comp 60 {1, 2, 3, 4, 5, 7}) (shape 60 7 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 16 22,
      .tri 8 17 25,
      .tri 9 15 24,
      .tri 10 18 28,
      .tri 11 12 23,
      .tri 13 14 27,
      .tri 19 20 21,
      .pair 26 29])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 61, t = 7, q = 0, h = 3. -/
theorem rowC_61_7_0 : Dec 61 (comp 61 {1, 2, 3, 4, 5, 7}) (shape 61 7 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 15 21,
      .tri 8 16 24,
      .tri 9 17 26,
      .tri 10 18 28,
      .tri 11 12 23,
      .tri 13 14 27,
      .tri 19 20 22,
      .pair 25 29,
      .unit 30])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 62, t = 7, q = 0, h = 3. -/
theorem rowC_62_7_0 : Dec 62 (comp 62 {1, 2, 3, 4, 5, 7}) (shape 62 7 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 20 26,
      .tri 8 17 25,
      .tri 9 15 24,
      .tri 10 18 28,
      .tri 11 12 23,
      .tri 13 14 27,
      .tri 19 21 22,
      .unit 29])
    (pm := .c5r 16 30) (by decide +kernel)

/-- base row C1, n = 65, t = 8, q = 0, h = 2. -/
theorem rowC_65_8_0 : Dec 65 (comp 65 {1, 2, 3, 4, 5, 7}) (shape 65 8 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 21 27,
      .tri 8 18 26,
      .tri 9 15 24,
      .tri 10 19 29,
      .tri 11 17 28,
      .tri 12 13 25,
      .tri 14 16 30,
      .tri 20 22 23,
      .pair 31 32])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 66, t = 8, q = 0, h = 2. -/
theorem rowC_66_8_0 : Dec 66 (comp 66 {1, 2, 3, 4, 5, 7}) (shape 66 8 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 21 27,
      .tri 8 18 26,
      .tri 9 23 32,
      .tri 10 19 29,
      .tri 11 17 28,
      .tri 12 13 25,
      .tri 14 16 30,
      .tri 20 22 24,
      .pair 15 31])
    (pm := .half) (by decide +kernel)

/-- base row C1, n = 67, t = 8, q = 0, h = 3. -/
theorem rowC_67_8_0 : Dec 67 (comp 67 {1, 2, 3, 4, 5, 7}) (shape 67 8 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 27 33,
      .tri 8 18 26,
      .tri 9 23 32,
      .tri 10 19 29,
      .tri 11 17 28,
      .tri 12 13 25,
      .tri 14 16 30,
      .tri 21 22 24,
      .pair 15 20,
      .unit 31])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 68, t = 8, q = 0, h = 3. -/
theorem rowC_68_8_0 : Dec 68 (comp 68 {1, 2, 3, 4, 5, 7}) (shape 68 8 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 18 24,
      .tri 8 21 29,
      .tri 9 23 32,
      .tri 10 15 25,
      .tri 11 19 30,
      .tri 12 16 28,
      .tri 13 14 27,
      .tri 20 22 26,
      .pair 17 31,
      .unit 33])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 69, t = 8, q = 0, h = 4. -/
theorem rowC_69_8_0 : Dec 69 (comp 69 {1, 2, 3, 4, 5, 7}) (shape 69 8 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 17 23,
      .tri 8 16 24,
      .tri 9 19 28,
      .tri 10 15 25,
      .tri 11 20 31,
      .tri 12 21 33,
      .tri 13 22 34,
      .tri 14 18 32,
      .quadH 26 27 29 30])
    (pm := .none) (by decide +kernel)

/-- base row C1, n = 70, t = 8, q = 0, h = 4. -/
theorem rowC_70_8_0 : Dec 70 (comp 70 {1, 2, 3, 4, 5, 7}) (shape 70 8 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 18 24,
      .tri 9 22 31,
      .tri 10 15 25,
      .tri 11 19 30,
      .tri 12 16 28,
      .tri 13 14 27,
      .tri 17 20 33,
      .tri 21 23 26,
      .pair 8 29])
    (pm := .c5r 32 34) (by decide +kernel)

/-- base row C1, n = 72, t = 8, q = 0, h = 5. -/
theorem rowC_72_8_0 : Dec 72 (comp 72 {1, 2, 3, 4, 5, 7}) (shape 72 8 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 7]) (memC)
    (ps := [.tri 6 16 22,
      .tri 8 13 21,
      .tri 9 17 26,
      .tri 10 18 28,
      .tri 11 19 30,
      .tri 12 15 27,
      .tri 14 20 34,
      .tri 23 24 25,
      .pair 29 33,
      .pair 31 32,
      .unit 35])
    (pm := .half) (by decide +kernel)

/-- The `(n, t, q, h)` of the case-C rows. -/
def rowsC : List (ℕ × ℕ × ℕ × ℕ) := [(23, 1, 0, 2), (24, 1, 0, 2), (25, 1, 0, 3), (26, 1, 0, 3), (27, 1, 0, 4), (28, 1, 0, 4), (29, 2, 0, 2), (30, 2, 0, 2), (31, 2, 0, 3), (32, 2, 0, 3), (33, 2, 0, 4), (34, 2, 0, 4), (35, 2, 0, 5), (36, 2, 0, 5), (35, 3, 0, 2), (36, 3, 0, 2), (37, 3, 0, 3), (38, 3, 0, 3), (39, 3, 0, 4), (40, 3, 0, 4), (41, 3, 0, 5), (42, 3, 0, 5), (41, 4, 0, 2), (42, 4, 0, 2), (43, 4, 0, 3), (44, 4, 0, 3), (45, 4, 0, 4), (46, 4, 0, 4), (47, 4, 0, 5), (48, 4, 0, 5), (47, 5, 0, 2), (48, 5, 0, 2), (49, 5, 0, 3), (50, 5, 0, 3), (51, 5, 0, 4), (52, 5, 0, 4), (53, 6, 0, 2), (54, 6, 0, 2), (55, 6, 0, 3), (56, 6, 0, 3), (59, 7, 0, 2), (60, 7, 0, 2), (61, 7, 0, 3), (62, 7, 0, 3), (65, 8, 0, 2), (66, 8, 0, 2), (67, 8, 0, 3), (68, 8, 0, 3), (69, 8, 0, 4), (70, 8, 0, 4), (72, 8, 0, 5)]

theorem rowsC_dec {n t q h : ℕ} [NeZero n] (hm : (n, t, q, h) ∈ rowsC) :
    Dec n (comp n {1, 2, 3, 4, 5, 7}) (shape n t q h) := by
  simp only [rowsC, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [rowC_23_1_0, rowC_24_1_0, rowC_25_1_0, rowC_26_1_0, rowC_27_1_0, rowC_28_1_0, rowC_29_2_0, rowC_30_2_0, rowC_31_2_0, rowC_32_2_0, rowC_33_2_0, rowC_34_2_0, rowC_35_2_0, rowC_36_2_0, rowC_35_3_0, rowC_36_3_0, rowC_37_3_0, rowC_38_3_0, rowC_39_3_0, rowC_40_3_0, rowC_41_3_0, rowC_42_3_0, rowC_41_4_0, rowC_42_4_0, rowC_43_4_0, rowC_44_4_0, rowC_45_4_0, rowC_46_4_0, rowC_47_4_0, rowC_48_4_0, rowC_47_5_0, rowC_48_5_0, rowC_49_5_0, rowC_50_5_0, rowC_51_5_0, rowC_52_5_0, rowC_53_6_0, rowC_54_6_0, rowC_55_6_0, rowC_56_6_0, rowC_59_7_0, rowC_60_7_0, rowC_61_7_0, rowC_62_7_0, rowC_65_8_0, rowC_66_8_0, rowC_67_8_0, rowC_68_8_0, rowC_69_8_0, rowC_70_8_0, rowC_72_8_0]

end KS34
end Alspach
