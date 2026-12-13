module

public import Alspach.KS34Cert

@[expose] public section

/-! # KS34: certified rows, case D1 (generated from V's tables)

43 rows `Dec n (comp n S) (shape n t q h)`, `S = {1, 2, 3, 4, 5, 6, 7}`, each by `dec_of_row` and
`decide +kernel` on the row certificate. `rowsD1_dec` dispatches on `(n, t, q, h)`. -/

namespace Alspach
namespace KS34

theorem memD1 (x : ℕ) : x ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) ↔ x ∈ [1, 2, 3, 4, 5, 6, 7] := by simp

/-- base row D1, n = 27, t = 1, q = 0, h = 3. -/
theorem rowD_27_1_0 : Dec 27 (comp 27 {1, 2, 3, 4, 5, 6, 7}) (shape 27 1 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 9 10,
      .pair 11 12,
      .unit 13])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 28, t = 1, q = 0, h = 3. -/
theorem rowD_28_1_0 : Dec 28 (comp 28 {1, 2, 3, 4, 5, 6, 7}) (shape 28 1 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 9 11,
      .dean 13 10 12])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 29, t = 1, q = 0, h = 4. -/
theorem rowD_29_1_0 : Dec 29 (comp 29 {1, 2, 3, 4, 5, 6, 7}) (shape 29 1 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 9 12,
      .pair 10 11,
      .pair 13 14])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 30, t = 1, q = 0, h = 4. -/
theorem rowD_30_1_0 : Dec 30 (comp 30 {1, 2, 3, 4, 5, 6, 7}) (shape 30 1 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 9 13,
      .pair 10 11])
    (pm := .c5r 12 14) (by decide +kernel)

/-- base row D1, n = 31, t = 1, q = 0, h = 5. -/
theorem rowD_31_1_0 : Dec 31 (comp 31 {1, 2, 3, 4, 5, 6, 7}) (shape 31 1 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 9 14,
      .pair 10 11,
      .pair 12 13,
      .unit 15])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 32, t = 1, q = 0, h = 5. -/
theorem rowD_32_1_0 : Dec 32 (comp 32 {1, 2, 3, 4, 5, 6, 7}) (shape 32 1 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 9 15,
      .pair 10 11,
      .dean 13 12 14])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 33, t = 1, q = 0, h = 6. -/
theorem rowD_33_1_0 : Dec 33 (comp 33 {1, 2, 3, 4, 5, 6, 7}) (shape 33 1 0 6) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 11 12,
      .quadH 8 9 13 14,
      .pair 15 16])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 33, t = 1, q = 1, h = 2. -/
theorem rowD_33_1_1 : Dec 33 (comp 33 {1, 2, 3, 4, 5, 6, 7}) (shape 33 1 1 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 11 12,
      .quad 8 9 13 14,
      .pair 15 16])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 34, t = 1, q = 0, h = 6. -/
theorem rowD_34_1_0 : Dec 34 (comp 34 {1, 2, 3, 4, 5, 6, 7}) (shape 34 1 0 6) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 16,
      .quadH 9 11 13 15])
    (pm := .c5r 12 14) (by decide +kernel)

/-- base row D1, n = 34, t = 1, q = 1, h = 2. -/
theorem rowD_34_1_1 : Dec 34 (comp 34 {1, 2, 3, 4, 5, 6, 7}) (shape 34 1 1 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 16,
      .quad 9 11 13 15])
    (pm := .c5r 12 14) (by decide +kernel)

/-- base row D1, n = 35, t = 1, q = 0, h = 7. -/
theorem rowD_35_1_0 : Dec 35 (comp 35 {1, 2, 3, 4, 5, 6, 7}) (shape 35 1 0 7) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 12 13,
      .quadH 8 9 14 15,
      .unit 11,
      .pair 16 17])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 35, t = 1, q = 1, h = 3. -/
theorem rowD_35_1_1 : Dec 35 (comp 35 {1, 2, 3, 4, 5, 6, 7}) (shape 35 1 1 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 12 13,
      .quad 8 9 14 15,
      .unit 11,
      .pair 16 17])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 36, t = 1, q = 0, h = 7. -/
theorem rowD_36_1_0 : Dec 36 (comp 36 {1, 2, 3, 4, 5, 6, 7}) (shape 36 1 0 7) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 12 14,
      .quadH 8 9 15 16,
      .pair 11 13,
      .unit 17])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 36, t = 1, q = 1, h = 3. -/
theorem rowD_36_1_1 : Dec 36 (comp 36 {1, 2, 3, 4, 5, 6, 7}) (shape 36 1 1 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 12 14,
      .quad 8 9 15 16,
      .pair 11 13,
      .unit 17])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 37, t = 1, q = 0, h = 8. -/
theorem rowD_37_1_0 : Dec 37 (comp 37 {1, 2, 3, 4, 5, 6, 7}) (shape 37 1 0 8) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 11 18,
      .quadH 9 10 12 13,
      .quadH 14 15 16 17])
    (pm := .none) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 37, t = 1, q = 1, h = 4. -/
theorem rowD_37_1_1 : Dec 37 (comp 37 {1, 2, 3, 4, 5, 6, 7}) (shape 37 1 1 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 11 18,
      .quad 9 10 12 13,
      .quadH 14 15 16 17])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 38, t = 1, q = 0, h = 8. -/
theorem rowD_38_1_0 : Dec 38 (comp 38 {1, 2, 3, 4, 5, 6, 7}) (shape 38 1 0 8) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 12 16,
      .quadH 8 9 14 15,
      .pair 11 13,
      .pair 17 18])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 38, t = 1, q = 1, h = 4. -/
theorem rowD_38_1_1 : Dec 38 (comp 38 {1, 2, 3, 4, 5, 6, 7}) (shape 38 1 1 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 12 16,
      .quad 8 9 14 15,
      .pair 11 13,
      .pair 17 18])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 39, t = 1, q = 0, h = 9. -/
theorem rowD_39_1_0 : Dec 39 (comp 39 {1, 2, 3, 4, 5, 6, 7}) (shape 39 1 0 9) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 13 16,
      .quadH 8 9 11 12,
      .pair 14 15,
      .pair 17 18,
      .unit 19])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 39, t = 1, q = 1, h = 5. -/
theorem rowD_39_1_1 : Dec 39 (comp 39 {1, 2, 3, 4, 5, 6, 7}) (shape 39 1 1 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 13 16,
      .quad 8 9 11 12,
      .pair 14 15,
      .pair 17 18,
      .unit 19])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 40, t = 1, q = 0, h = 9. -/
theorem rowD_40_1_0 : Dec 40 (comp 40 {1, 2, 3, 4, 5, 6, 7}) (shape 40 1 0 9) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 14 16,
      .quadH 8 9 11 12,
      .pair 13 15,
      .pair 17 18,
      .unit 19])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 40, t = 1, q = 1, h = 5. -/
theorem rowD_40_1_1 : Dec 40 (comp 40 {1, 2, 3, 4, 5, 6, 7}) (shape 40 1 1 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 10 14 16,
      .quad 8 9 11 12,
      .pair 13 15,
      .pair 17 18,
      .unit 19])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 32, t = 2, q = 0, h = 2. -/
theorem rowD_32_2_0 : Dec 32 (comp 32 {1, 2, 3, 4, 5, 6, 7}) (shape 32 2 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 14,
      .tri 9 11 12,
      .pair 13 15])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 33, t = 2, q = 0, h = 3. -/
theorem rowD_33_2_0 : Dec 33 (comp 33 {1, 2, 3, 4, 5, 6, 7}) (shape 33 2 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 15,
      .tri 9 11 13,
      .pair 12 14,
      .unit 16])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 34, t = 2, q = 0, h = 3. -/
theorem rowD_34_2_0 : Dec 34 (comp 34 {1, 2, 3, 4, 5, 6, 7}) (shape 34 2 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 12 14,
      .tri 10 11 13,
      .unit 9,
      .pair 15 16])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 35, t = 2, q = 0, h = 4. -/
theorem rowD_35_2_0 : Dec 35 (comp 35 {1, 2, 3, 4, 5, 6, 7}) (shape 35 2 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 11 16,
      .tri 10 12 13,
      .pair 9 14,
      .pair 15 17])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 36, t = 2, q = 0, h = 4. -/
theorem rowD_36_2_0 : Dec 36 (comp 36 {1, 2, 3, 4, 5, 6, 7}) (shape 36 2 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 13 15,
      .tri 10 12 14,
      .pair 9 11,
      .pair 16 17])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 37, t = 2, q = 0, h = 5. -/
theorem rowD_37_2_0 : Dec 37 (comp 37 {1, 2, 3, 4, 5, 6, 7}) (shape 37 2 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 11 12 14,
      .pair 9 13,
      .pair 15 16,
      .unit 17])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 38, t = 2, q = 0, h = 5. -/
theorem rowD_38_2_0 : Dec 38 (comp 38 {1, 2, 3, 4, 5, 6, 7}) (shape 38 2 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 11 12 15,
      .unit 9,
      .pair 13 14,
      .pair 16 17])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 39, t = 2, q = 0, h = 6. -/
theorem rowD_39_2_0 : Dec 39 (comp 39 {1, 2, 3, 4, 5, 6, 7}) (shape 39 2 0 6) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 11 12 16,
      .pair 9 14,
      .quadH 13 15 17 19])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 39, t = 2, q = 1, h = 2. -/
theorem rowD_39_2_1 : Dec 39 (comp 39 {1, 2, 3, 4, 5, 6, 7}) (shape 39 2 1 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 11 12 16,
      .pair 9 14,
      .quad 13 15 17 19])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 40, t = 2, q = 0, h = 6. -/
theorem rowD_40_2_0 : Dec 40 (comp 40 {1, 2, 3, 4, 5, 6, 7}) (shape 40 2 0 6) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 11 12 17,
      .pair 9 19,
      .quadH 13 14 15 16])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 40, t = 2, q = 1, h = 2. -/
theorem rowD_40_2_1 : Dec 40 (comp 40 {1, 2, 3, 4, 5, 6, 7}) (shape 40 2 1 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 11 12 17,
      .pair 9 19,
      .quad 13 14 15 16])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 41, t = 2, q = 0, h = 7. -/
theorem rowD_41_2_0 : Dec 41 (comp 41 {1, 2, 3, 4, 5, 6, 7}) (shape 41 2 0 7) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 12 14 15,
      .pair 9 11,
      .quadH 13 16 17 20,
      .unit 19])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 41, t = 2, q = 1, h = 3. -/
theorem rowD_41_2_1 : Dec 41 (comp 41 {1, 2, 3, 4, 5, 6, 7}) (shape 41 2 1 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 12 14 15,
      .pair 9 11,
      .quad 13 16 17 20,
      .unit 19])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 42, t = 2, q = 0, h = 7. -/
theorem rowD_42_2_0 : Dec 42 (comp 42 {1, 2, 3, 4, 5, 6, 7}) (shape 42 2 0 7) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 12 14 16,
      .quadH 9 11 13 15,
      .unit 17,
      .pair 19 20])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 42, t = 2, q = 1, h = 3. -/
theorem rowD_42_2_1 : Dec 42 (comp 42 {1, 2, 3, 4, 5, 6, 7}) (shape 42 2 1 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 12 14 16,
      .quad 9 11 13 15,
      .unit 17,
      .pair 19 20])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 43, t = 2, q = 0, h = 8. -/
theorem rowD_43_2_0 : Dec 43 (comp 43 {1, 2, 3, 4, 5, 6, 7}) (shape 43 2 0 8) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .quadH 12 15 19 21,
      .quadH 13 14 16 17])
    (pm := .none) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 43, t = 2, q = 1, h = 4. -/
theorem rowD_43_2_1 : Dec 43 (comp 43 {1, 2, 3, 4, 5, 6, 7}) (shape 43 2 1 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .quad 12 15 19 21,
      .quadH 13 14 16 17])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 44, t = 2, q = 0, h = 8. -/
theorem rowD_44_2_0 : Dec 44 (comp 44 {1, 2, 3, 4, 5, 6, 7}) (shape 44 2 0 8) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 9 17,
      .tri 10 14 20,
      .pair 11 12,
      .pair 13 15,
      .quadH 16 19 18 21])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 44, t = 2, q = 1, h = 4. -/
theorem rowD_44_2_1 : Dec 44 (comp 44 {1, 2, 3, 4, 5, 6, 7}) (shape 44 2 1 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 9 17,
      .tri 10 14 20,
      .pair 11 12,
      .pair 13 15,
      .quad 16 18 19 21])
    (pm := .half) (by decide +kernel)

/-- base row D1, n = 45, t = 2, q = 0, h = 9. -/
theorem rowD_45_2_0 : Dec 45 (comp 45 {1, 2, 3, 4, 5, 6, 7}) (shape 45 2 0 9) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 14 15 16,
      .quadH 9 11 17 19,
      .pair 12 13,
      .pair 20 21,
      .unit 22])
    (pm := .none) (by decide +kernel)

/-- base row D1, n = 45, t = 2, q = 1, h = 5. -/
theorem rowD_45_2_1 : Dec 45 (comp 45 {1, 2, 3, 4, 5, 6, 7}) (shape 45 2 1 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 5, 6, 7]) (memD1)
    (ps := [.tri 8 10 18,
      .tri 14 15 16,
      .quad 9 11 17 19,
      .pair 12 13,
      .pair 20 21,
      .unit 22])
    (pm := .none) (by decide +kernel)

/-- The `(n, t, q, h)` of the case-D1 rows. -/
def rowsD1 : List (ℕ × ℕ × ℕ × ℕ) := [(27, 1, 0, 3), (28, 1, 0, 3), (29, 1, 0, 4), (30, 1, 0, 4), (31, 1, 0, 5), (32, 1, 0, 5), (33, 1, 0, 6), (33, 1, 1, 2), (34, 1, 0, 6), (34, 1, 1, 2), (35, 1, 0, 7), (35, 1, 1, 3), (36, 1, 0, 7), (36, 1, 1, 3), (37, 1, 0, 8), (37, 1, 1, 4), (38, 1, 0, 8), (38, 1, 1, 4), (39, 1, 0, 9), (39, 1, 1, 5), (40, 1, 0, 9), (40, 1, 1, 5), (32, 2, 0, 2), (33, 2, 0, 3), (34, 2, 0, 3), (35, 2, 0, 4), (36, 2, 0, 4), (37, 2, 0, 5), (38, 2, 0, 5), (39, 2, 0, 6), (39, 2, 1, 2), (40, 2, 0, 6), (40, 2, 1, 2), (41, 2, 0, 7), (41, 2, 1, 3), (42, 2, 0, 7), (42, 2, 1, 3), (43, 2, 0, 8), (43, 2, 1, 4), (44, 2, 0, 8), (44, 2, 1, 4), (45, 2, 0, 9), (45, 2, 1, 5)]

theorem rowsD1_dec {n t q h : ℕ} [NeZero n] (hm : (n, t, q, h) ∈ rowsD1) :
    Dec n (comp n {1, 2, 3, 4, 5, 6, 7}) (shape n t q h) := by
  simp only [rowsD1, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [rowD_27_1_0, rowD_28_1_0, rowD_29_1_0, rowD_30_1_0, rowD_31_1_0, rowD_32_1_0, rowD_33_1_0, rowD_33_1_1, rowD_34_1_0, rowD_34_1_1, rowD_35_1_0, rowD_35_1_1, rowD_36_1_0, rowD_36_1_1, rowD_37_1_0, rowD_37_1_1, rowD_38_1_0, rowD_38_1_1, rowD_39_1_0, rowD_39_1_1, rowD_40_1_0, rowD_40_1_1, rowD_32_2_0, rowD_33_2_0, rowD_34_2_0, rowD_35_2_0, rowD_36_2_0, rowD_37_2_0, rowD_38_2_0, rowD_39_2_0, rowD_39_2_1, rowD_40_2_0, rowD_40_2_1, rowD_41_2_0, rowD_41_2_1, rowD_42_2_0, rowD_42_2_1, rowD_43_2_0, rowD_43_2_1, rowD_44_2_0, rowD_44_2_1, rowD_45_2_0, rowD_45_2_1]

end KS34
end Alspach
