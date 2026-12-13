module

public import Alspach.KS34Cert

@[expose] public section

/-! # KS34: certified rows, case A (generated from V's tables)

21 rows `Dec n (comp n S) (shape n t q h)`, `S = {1, 2, 3, 4}`, each by `dec_of_row` and
`decide +kernel` on the row certificate. `rowsA_dec` dispatches on `(n, t, q, h)`. -/

namespace Alspach
namespace KS34

theorem memA (x : ℕ) : x ∈ ({1, 2, 3, 4} : Finset ℕ) ↔ x ∈ [1, 2, 3, 4] := by simp

/-- base row A1, n = 19, t = 1, q = 0, h = 2. -/
theorem rowA_19_1_0 : Dec 19 (comp 19 {1, 2, 3, 4}) (shape 19 1 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 6 8,
      .pair 7 9])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 20, t = 1, q = 0, h = 2. -/
theorem rowA_20_1_0 : Dec 20 (comp 20 {1, 2, 3, 4}) (shape 20 1 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 6 9,
      .pair 7 8])
    (pm := .half) (by decide +kernel)

/-- base row A1, n = 21, t = 1, q = 0, h = 3. -/
theorem rowA_21_1_0 : Dec 21 (comp 21 {1, 2, 3, 4}) (shape 21 1 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 9,
      .pair 6 8,
      .unit 10])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 22, t = 1, q = 0, h = 3. -/
theorem rowA_22_1_0 : Dec 22 (comp 22 {1, 2, 3, 4}) (shape 22 1 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 10,
      .unit 9])
    (pm := .c5r 6 8) (by decide +kernel)

/-- base row A1, n = 25, t = 2, q = 0, h = 2. -/
theorem rowA_25_2_0 : Dec 25 (comp 25 {1, 2, 3, 4}) (shape 25 2 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 9 11,
      .tri 7 8 10,
      .pair 6 12])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 26, t = 2, q = 0, h = 2. -/
theorem rowA_26_2_0 : Dec 26 (comp 26 {1, 2, 3, 4}) (shape 26 2 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 12,
      .tri 6 9 11])
    (pm := .c5r 8 10) (by decide +kernel)

/-- base row A1, n = 27, t = 2, q = 0, h = 3. -/
theorem rowA_27_2_0 : Dec 27 (comp 27 {1, 2, 3, 4}) (shape 27 2 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 6 11,
      .tri 8 9 10,
      .unit 7,
      .pair 12 13])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 28, t = 2, q = 0, h = 3. -/
theorem rowA_28_2_0 : Dec 28 (comp 28 {1, 2, 3, 4}) (shape 28 2 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 8 13,
      .tri 6 10 12,
      .pair 7 9,
      .unit 11])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 29, t = 2, q = 0, h = 4. -/
theorem rowA_29_2_0 : Dec 29 (comp 29 {1, 2, 3, 4}) (shape 29 2 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 6 11,
      .tri 7 8 14,
      .quadH 9 10 12 13])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 30, t = 2, q = 0, h = 4. -/
theorem rowA_30_2_0 : Dec 30 (comp 30 {1, 2, 3, 4}) (shape 30 2 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 12,
      .tri 6 8 14,
      .pair 9 10,
      .pair 11 13])
    (pm := .half) (by decide +kernel)

/-- base row A1, n = 32, t = 2, q = 0, h = 5. -/
theorem rowA_32_2_0 : Dec 32 (comp 32 {1, 2, 3, 4}) (shape 32 2 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 12,
      .tri 6 8 14,
      .pair 9 10,
      .pair 11 13,
      .unit 15])
    (pm := .half) (by decide +kernel)

/-- base row A1, n = 31, t = 3, q = 0, h = 2. -/
theorem rowA_31_3_0 : Dec 31 (comp 31 {1, 2, 3, 4}) (shape 31 3 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 6 8 14,
      .tri 7 11 13,
      .tri 9 10 12,
      .pair 5 15])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 32, t = 3, q = 0, h = 2. -/
theorem rowA_32_3_0 : Dec 32 (comp 32 {1, 2, 3, 4}) (shape 32 3 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 12,
      .tri 6 8 14,
      .tri 9 10 13,
      .pair 11 15])
    (pm := .half) (by decide +kernel)

/-- base row A1, n = 33, t = 3, q = 0, h = 3. -/
theorem rowA_33_3_0 : Dec 33 (comp 33 {1, 2, 3, 4}) (shape 33 3 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 12,
      .tri 6 8 14,
      .tri 9 11 13,
      .unit 10,
      .pair 15 16])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 34, t = 3, q = 0, h = 3. -/
theorem rowA_34_3_0 : Dec 34 (comp 34 {1, 2, 3, 4}) (shape 34 3 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 12,
      .tri 6 8 14,
      .tri 10 11 13,
      .unit 9,
      .pair 15 16])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 35, t = 3, q = 0, h = 4. -/
theorem rowA_35_3_0 : Dec 35 (comp 35 {1, 2, 3, 4}) (shape 35 3 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 6 11,
      .tri 7 9 16,
      .tri 8 10 17,
      .quadH 12 13 14 15])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 36, t = 3, q = 0, h = 4. -/
theorem rowA_36_3_0 : Dec 36 (comp 36 {1, 2, 3, 4}) (shape 36 3 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 7 12,
      .tri 6 8 14,
      .tri 10 11 15,
      .pair 9 13,
      .pair 16 17])
    (pm := .half) (by decide +kernel)

/-- base row A1, n = 37, t = 4, q = 0, h = 2. -/
theorem rowA_37_4_0 : Dec 37 (comp 37 {1, 2, 3, 4}) (shape 37 4 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 10 15,
      .tri 6 7 13,
      .tri 8 9 17,
      .tri 11 12 14,
      .pair 16 18])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 38, t = 4, q = 0, h = 2. -/
theorem rowA_38_4_0 : Dec 38 (comp 38 {1, 2, 3, 4}) (shape 38 4 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 9 14,
      .tri 6 7 13,
      .tri 8 10 18,
      .tri 11 12 15,
      .pair 16 17])
    (pm := .half) (by decide +kernel)

/-- base row A1, n = 39, t = 4, q = 0, h = 3. -/
theorem rowA_39_4_0 : Dec 39 (comp 39 {1, 2, 3, 4}) (shape 39 4 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 10 15,
      .tri 6 7 13,
      .tri 8 9 17,
      .tri 11 12 16,
      .unit 14,
      .pair 18 19])
    (pm := .none) (by decide +kernel)

/-- base row A1, n = 40, t = 4, q = 0, h = 3. -/
theorem rowA_40_4_0 : Dec 40 (comp 40 {1, 2, 3, 4}) (shape 40 4 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4]) (memA)
    (ps := [.tri 5 9 14,
      .tri 6 7 13,
      .tri 8 10 18,
      .tri 11 12 17,
      .pair 15 16,
      .unit 19])
    (pm := .half) (by decide +kernel)

/-- The `(n, t, q, h)` of the case-A rows. -/
def rowsA : List (ℕ × ℕ × ℕ × ℕ) := [(19, 1, 0, 2), (20, 1, 0, 2), (21, 1, 0, 3), (22, 1, 0, 3), (25, 2, 0, 2), (26, 2, 0, 2), (27, 2, 0, 3), (28, 2, 0, 3), (29, 2, 0, 4), (30, 2, 0, 4), (32, 2, 0, 5), (31, 3, 0, 2), (32, 3, 0, 2), (33, 3, 0, 3), (34, 3, 0, 3), (35, 3, 0, 4), (36, 3, 0, 4), (37, 4, 0, 2), (38, 4, 0, 2), (39, 4, 0, 3), (40, 4, 0, 3)]

theorem rowsA_dec {n t q h : ℕ} [NeZero n] (hm : (n, t, q, h) ∈ rowsA) :
    Dec n (comp n {1, 2, 3, 4}) (shape n t q h) := by
  simp only [rowsA, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [rowA_19_1_0, rowA_20_1_0, rowA_21_1_0, rowA_22_1_0, rowA_25_2_0, rowA_26_2_0, rowA_27_2_0, rowA_28_2_0, rowA_29_2_0, rowA_30_2_0, rowA_32_2_0, rowA_31_3_0, rowA_32_3_0, rowA_33_3_0, rowA_34_3_0, rowA_35_3_0, rowA_36_3_0, rowA_37_4_0, rowA_38_4_0, rowA_39_4_0, rowA_40_4_0]

end KS34
end Alspach
