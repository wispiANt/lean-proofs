module

public import Alspach.KS34Cert

@[expose] public section

/-! # KS34: certified rows, case B (generated from V's tables)

31 rows `Dec n (comp n S) (shape n t q h)`, `S = {1, 2, 3, 4, 6}`, each by `dec_of_row` and
`decide +kernel` on the row certificate. `rowsB_dec` dispatches on `(n, t, q, h)`. -/

namespace Alspach
namespace KS34

theorem memB (x : ℕ) : x ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ↔ x ∈ [1, 2, 3, 4, 6] := by simp

/-- base row B1, n = 21, t = 1, q = 0, h = 2. -/
theorem rowB_21_1_0 : Dec 21 (comp 21 {1, 2, 3, 4, 6}) (shape 21 1 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 7 9,
      .pair 8 10])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 22, t = 1, q = 0, h = 2. -/
theorem rowB_22_1_0 : Dec 22 (comp 22 {1, 2, 3, 4, 6}) (shape 22 1 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 7 10,
      .pair 8 9])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 23, t = 1, q = 0, h = 3. -/
theorem rowB_23_1_0 : Dec 23 (comp 23 {1, 2, 3, 4, 6}) (shape 23 1 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 8 10,
      .pair 7 9,
      .unit 11])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 24, t = 1, q = 0, h = 3. -/
theorem rowB_24_1_0 : Dec 24 (comp 24 {1, 2, 3, 4, 6}) (shape 24 1 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 9 10,
      .pair 7 8,
      .unit 11])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 27, t = 2, q = 0, h = 2. -/
theorem rowB_27_2_0 : Dec 27 (comp 27 {1, 2, 3, 4, 6}) (shape 27 2 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 7 12,
      .tri 8 9 10,
      .pair 11 13])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 28, t = 2, q = 0, h = 2. -/
theorem rowB_28_2_0 : Dec 28 (comp 28 {1, 2, 3, 4, 6}) (shape 28 2 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 7 12,
      .tri 8 9 11,
      .pair 10 13])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 29, t = 2, q = 0, h = 3. -/
theorem rowB_29_2_0 : Dec 29 (comp 29 {1, 2, 3, 4, 6}) (shape 29 2 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 7 12,
      .tri 8 10 11,
      .unit 9,
      .pair 13 14])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 30, t = 2, q = 0, h = 3. -/
theorem rowB_30_2_0 : Dec 30 (comp 30 {1, 2, 3, 4, 6}) (shape 30 2 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 9 14,
      .tri 8 10 12,
      .unit 7,
      .pair 11 13])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 33, t = 3, q = 0, h = 2. -/
theorem rowB_33_3_0 : Dec 33 (comp 33 {1, 2, 3, 4, 6}) (shape 33 3 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 8 13,
      .tri 7 9 16,
      .tri 10 11 12,
      .pair 14 15])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 34, t = 3, q = 0, h = 2. -/
theorem rowB_34_3_0 : Dec 34 (comp 34 {1, 2, 3, 4, 6}) (shape 34 3 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 10 15,
      .tri 7 9 16,
      .tri 8 12 14,
      .pair 11 13])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 35, t = 3, q = 0, h = 3. -/
theorem rowB_35_3_0 : Dec 35 (comp 35 {1, 2, 3, 4, 6}) (shape 35 3 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 8 13,
      .tri 7 9 16,
      .tri 10 11 14,
      .pair 12 15,
      .unit 17])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 36, t = 3, q = 0, h = 3. -/
theorem rowB_36_3_0 : Dec 36 (comp 36 {1, 2, 3, 4, 6}) (shape 36 3 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 8 13,
      .tri 7 9 16,
      .tri 10 12 14,
      .pair 11 15,
      .unit 17])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 37, t = 3, q = 0, h = 4. -/
theorem rowB_37_3_0 : Dec 37 (comp 37 {1, 2, 3, 4, 6}) (shape 37 3 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 9 14,
      .tri 7 10 17,
      .tri 8 11 18,
      .quadH 12 13 15 16])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 38, t = 3, q = 0, h = 4. -/
theorem rowB_38_3_0 : Dec 38 (comp 38 {1, 2, 3, 4, 6}) (shape 38 3 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 12 17,
      .tri 7 9 16,
      .tri 8 10 18,
      .pair 11 13,
      .pair 14 15])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 39, t = 3, q = 0, h = 5. -/
theorem rowB_39_3_0 : Dec 39 (comp 39 {1, 2, 3, 4, 6}) (shape 39 3 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 12 17,
      .tri 7 9 16,
      .tri 8 10 18,
      .pair 11 13,
      .pair 14 15,
      .unit 19])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 40, t = 3, q = 0, h = 5. -/
theorem rowB_40_3_0 : Dec 40 (comp 40 {1, 2, 3, 4, 6}) (shape 40 3 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 12 17,
      .tri 7 9 16,
      .tri 8 10 18,
      .pair 11 13,
      .pair 14 15,
      .unit 19])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 39, t = 4, q = 0, h = 2. -/
theorem rowB_39_4_0 : Dec 39 (comp 39 {1, 2, 3, 4, 6}) (shape 39 4 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 11 16,
      .tri 7 8 15,
      .tri 9 10 19,
      .tri 12 13 14,
      .pair 17 18])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 40, t = 4, q = 0, h = 2. -/
theorem rowB_40_4_0 : Dec 40 (comp 40 {1, 2, 3, 4, 6}) (shape 40 4 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 8 13,
      .tri 7 9 16,
      .tri 10 12 18,
      .tri 11 14 15,
      .pair 17 19])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 41, t = 4, q = 0, h = 3. -/
theorem rowB_41_4_0 : Dec 41 (comp 41 {1, 2, 3, 4, 6}) (shape 41 4 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 14 19,
      .tri 7 8 15,
      .tri 9 11 20,
      .tri 12 13 16,
      .pair 10 17,
      .unit 18])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 42, t = 4, q = 0, h = 3. -/
theorem rowB_42_4_0 : Dec 42 (comp 42 {1, 2, 3, 4, 6}) (shape 42 4 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 10 15,
      .tri 7 11 18,
      .tri 8 9 17,
      .tri 12 14 16,
      .unit 13,
      .pair 19 20])
    (pm := .half) (by decide +kernel)

/-- mod-n instance (pi_t read mod n), n = 43, t = 4, q = 0, h = 4. -/
theorem rowB_43_4_0 : Dec 43 (comp 43 {1, 2, 3, 4, 6}) (shape 43 4 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 9 14,
      .tri 7 13 20,
      .tri 8 11 19,
      .tri 10 12 21,
      .quadH 15 16 17 18])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 44, t = 4, q = 0, h = 4. -/
theorem rowB_44_4_0 : Dec 44 (comp 44 {1, 2, 3, 4, 6}) (shape 44 4 0 4) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 11 16,
      .tri 7 13 20,
      .tri 8 10 18,
      .tri 9 12 21,
      .pair 14 15,
      .pair 17 19])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 45, t = 4, q = 0, h = 5. -/
theorem rowB_45_4_0 : Dec 45 (comp 45 {1, 2, 3, 4, 6}) (shape 45 4 0 5) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 11 16,
      .tri 7 13 20,
      .tri 8 10 18,
      .tri 9 12 21,
      .pair 14 15,
      .pair 17 19,
      .unit 22])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 45, t = 5, q = 0, h = 2. -/
theorem rowB_45_5_0 : Dec 45 (comp 45 {1, 2, 3, 4, 6}) (shape 45 5 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 17 22,
      .tri 7 13 20,
      .tri 8 10 18,
      .tri 9 12 21,
      .tri 14 15 16,
      .pair 11 19])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 46, t = 5, q = 0, h = 2. -/
theorem rowB_46_5_0 : Dec 46 (comp 46 {1, 2, 3, 4, 6}) (shape 46 5 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 17 22,
      .tri 7 13 20,
      .tri 8 10 18,
      .tri 9 12 21,
      .tri 11 16 19,
      .pair 14 15])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 47, t = 5, q = 0, h = 3. -/
theorem rowB_47_5_0 : Dec 47 (comp 47 {1, 2, 3, 4, 6}) (shape 47 5 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 18 23,
      .tri 7 13 20,
      .tri 8 11 19,
      .tri 10 12 22,
      .tri 14 16 17,
      .pair 9 15,
      .unit 21])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 48, t = 5, q = 0, h = 3. -/
theorem rowB_48_5_0 : Dec 48 (comp 48 {1, 2, 3, 4, 6}) (shape 48 5 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 17 22,
      .tri 7 13 20,
      .tri 8 10 18,
      .tri 9 12 21,
      .tri 11 14 23,
      .pair 15 16,
      .unit 19])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 51, t = 6, q = 0, h = 2. -/
theorem rowB_51_6_0 : Dec 51 (comp 51 {1, 2, 3, 4, 6}) (shape 51 6 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 13 18,
      .tri 7 15 22,
      .tri 8 16 24,
      .tri 9 10 19,
      .tri 11 12 23,
      .tri 14 17 20,
      .pair 21 25])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 52, t = 6, q = 0, h = 2. -/
theorem rowB_52_6_0 : Dec 52 (comp 52 {1, 2, 3, 4, 6}) (shape 52 6 0 2) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 13 18,
      .tri 7 15 22,
      .tri 8 16 24,
      .tri 9 10 19,
      .tri 11 12 23,
      .tri 14 17 21,
      .pair 20 25])
    (pm := .half) (by decide +kernel)

/-- base row B1, n = 53, t = 6, q = 0, h = 3. -/
theorem rowB_53_6_0 : Dec 53 (comp 53 {1, 2, 3, 4, 6}) (shape 53 6 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 13 18,
      .tri 7 12 19,
      .tri 8 14 22,
      .tri 9 15 24,
      .tri 10 11 21,
      .tri 16 17 20,
      .unit 23,
      .pair 25 26])
    (pm := .none) (by decide +kernel)

/-- base row B1, n = 54, t = 6, q = 0, h = 3. -/
theorem rowB_54_6_0 : Dec 54 (comp 54 {1, 2, 3, 4, 6}) (shape 54 6 0 3) :=
  dec_of_row (Sl := [1, 2, 3, 4, 6]) (memB)
    (ps := [.tri 5 17 22,
      .tri 7 8 15,
      .tri 9 10 19,
      .tri 11 13 24,
      .tri 12 14 26,
      .tri 16 18 20,
      .pair 21 23,
      .unit 25])
    (pm := .half) (by decide +kernel)

/-- The `(n, t, q, h)` of the case-B rows. -/
def rowsB : List (ℕ × ℕ × ℕ × ℕ) := [(21, 1, 0, 2), (22, 1, 0, 2), (23, 1, 0, 3), (24, 1, 0, 3), (27, 2, 0, 2), (28, 2, 0, 2), (29, 2, 0, 3), (30, 2, 0, 3), (33, 3, 0, 2), (34, 3, 0, 2), (35, 3, 0, 3), (36, 3, 0, 3), (37, 3, 0, 4), (38, 3, 0, 4), (39, 3, 0, 5), (40, 3, 0, 5), (39, 4, 0, 2), (40, 4, 0, 2), (41, 4, 0, 3), (42, 4, 0, 3), (43, 4, 0, 4), (44, 4, 0, 4), (45, 4, 0, 5), (45, 5, 0, 2), (46, 5, 0, 2), (47, 5, 0, 3), (48, 5, 0, 3), (51, 6, 0, 2), (52, 6, 0, 2), (53, 6, 0, 3), (54, 6, 0, 3)]

theorem rowsB_dec {n t q h : ℕ} [NeZero n] (hm : (n, t, q, h) ∈ rowsB) :
    Dec n (comp n {1, 2, 3, 4, 6}) (shape n t q h) := by
  simp only [rowsB, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [rowB_21_1_0, rowB_22_1_0, rowB_23_1_0, rowB_24_1_0, rowB_27_2_0, rowB_28_2_0, rowB_29_2_0, rowB_30_2_0, rowB_33_3_0, rowB_34_3_0, rowB_35_3_0, rowB_36_3_0, rowB_37_3_0, rowB_38_3_0, rowB_39_3_0, rowB_40_3_0, rowB_39_4_0, rowB_40_4_0, rowB_41_4_0, rowB_42_4_0, rowB_43_4_0, rowB_44_4_0, rowB_45_4_0, rowB_45_5_0, rowB_46_5_0, rowB_47_5_0, rowB_48_5_0, rowB_51_6_0, rowB_52_6_0, rowB_53_6_0, rowB_54_6_0]

end KS34
end Alspach
