module

public import Alspach.KS34Cert

@[expose] public section

/-! # KS34: the `n`-free `π_t` certificates of V §7.2 Case D (`S = {1, …, 7}`)

Generated from V's tables (a misprint in V corrected: D4 `π_14` uses `{20, 25, 45}`).
`setA K = {8, …, K}` and `setB K = {8, …, K + 1} \ {K}` are the two shapes of V's `S_t`.
Each theorem is `plain_of_free` with `decide +kernel` on the certificate; names `piD_<t>_<q><h>`
give the reading `shape n t q h` of `S_t`. -/

namespace Alspach
namespace KS34

open Finset

/-- `{8, …, K}`. -/
def setA (K : ℕ) : Finset ℕ := Icc 8 K

/-- `{8, …, K + 1} \ {K}`. -/
def setB (K : ℕ) : Finset ℕ := (Icc 8 (K + 1)).erase K

def listA (K : ℕ) : List ℕ := List.range' 8 (K + 1 - 8)

def listB (K : ℕ) : List ℕ := (List.range' 8 (K + 2 - 8)).filter (fun y => y != K)

theorem memDA (K x : ℕ) : x ∈ setA K ↔ x ∈ listA K := mem_Icc_range' 8 K x

theorem memDB (K x : ℕ) : x ∈ setB K ↔ x ∈ listB K := by
  simp only [setB, listB, Finset.mem_erase, Finset.mem_Icc, List.mem_filter, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor <;> intro h <;> omega

/-- D1, `t = 1`: `S_t = setB 18` as `shape n 1 2 0`. -/
theorem piD_1_20 {n : ℕ} [NeZero n] (hn : 2 * 19 < n) :
    Plain n (setB 18) (shape n 1 2 0) :=
  plain_of_free (Tl := listB 18) (B := 19) (memDB 18)
    (ps := [.tri 8 11 19,
      .quad 9 10 12 13,
      .quad 14 15 16 17]) (by decide +kernel) hn

/-- D1, `t = 1`: `S_t = setB 18` as `shape n 1 1 4`. -/
theorem piD_1_14 {n : ℕ} [NeZero n] (hn : 2 * 19 < n) :
    Plain n (setB 18) (shape n 1 1 4) :=
  plain_of_free (Tl := listB 18) (B := 19) (memDB 18)
    (ps := [.tri 8 11 19,
      .quad 9 10 12 13,
      .quadH 14 15 16 17]) (by decide +kernel) hn

/-- D1, `t = 1`: `S_t = setB 18` as `shape n 1 0 8`. -/
theorem piD_1_08 {n : ℕ} [NeZero n] (hn : 2 * 19 < n) :
    Plain n (setB 18) (shape n 1 0 8) :=
  plain_of_free (Tl := listB 18) (B := 19) (memDB 18)
    (ps := [.tri 8 11 19,
      .quadH 9 10 12 13,
      .quadH 14 15 16 17]) (by decide +kernel) hn

/-- D1, `t = 2`: `S_t = setB 21` as `shape n 2 2 0`. -/
theorem piD_2_20 {n : ℕ} [NeZero n] (hn : 2 * 22 < n) :
    Plain n (setB 21) (shape n 2 2 0) :=
  plain_of_free (Tl := listB 21) (B := 22) (memDB 21)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .quad 12 15 19 22,
      .quad 13 14 16 17]) (by decide +kernel) hn

/-- D1, `t = 2`: `S_t = setB 21` as `shape n 2 1 4`. -/
theorem piD_2_14 {n : ℕ} [NeZero n] (hn : 2 * 22 < n) :
    Plain n (setB 21) (shape n 2 1 4) :=
  plain_of_free (Tl := listB 21) (B := 22) (memDB 21)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .quad 12 15 19 22,
      .quadH 13 14 16 17]) (by decide +kernel) hn

/-- D1, `t = 2`: `S_t = setB 21` as `shape n 2 0 8`. -/
theorem piD_2_08 {n : ℕ} [NeZero n] (hn : 2 * 22 < n) :
    Plain n (setB 21) (shape n 2 0 8) :=
  plain_of_free (Tl := listB 21) (B := 22) (memDB 21)
    (ps := [.tri 8 10 18,
      .tri 9 11 20,
      .quadH 12 19 15 22,
      .quadH 13 14 16 17]) (by decide +kernel) hn

/-- D2, `t = 3`: `S_t = setA 22` as `shape n 3 1 2`. -/
theorem piD_3_12 {n : ℕ} [NeZero n] (hn : 2 * 22 < n) :
    Plain n (setA 22) (shape n 3 1 2) :=
  plain_of_free (Tl := listA 22) (B := 22) (memDA 22)
    (ps := [.tri 8 12 20,
      .tri 9 13 22,
      .tri 10 11 21,
      .quad 14 15 16 17,
      .pair 18 19]) (by decide +kernel) hn

/-- D2, `t = 3`: `S_t = setA 22` as `shape n 3 0 6`. -/
theorem piD_3_06 {n : ℕ} [NeZero n] (hn : 2 * 22 < n) :
    Plain n (setA 22) (shape n 3 0 6) :=
  plain_of_free (Tl := listA 22) (B := 22) (memDA 22)
    (ps := [.tri 8 12 20,
      .tri 9 13 22,
      .tri 10 11 21,
      .quadH 14 15 16 17,
      .pair 18 19]) (by decide +kernel) hn

/-- D2, `t = 4`: `S_t = setA 25` as `shape n 4 1 2`. -/
theorem piD_4_12 {n : ℕ} [NeZero n] (hn : 2 * 25 < n) :
    Plain n (setA 25) (shape n 4 1 2) :=
  plain_of_free (Tl := listA 25) (B := 25) (memDA 25)
    (ps := [.tri 8 12 20,
      .tri 9 14 23,
      .tri 10 15 25,
      .tri 11 13 24,
      .quad 16 17 18 19,
      .pair 21 22]) (by decide +kernel) hn

/-- D2, `t = 4`: `S_t = setA 25` as `shape n 4 0 6`. -/
theorem piD_4_06 {n : ℕ} [NeZero n] (hn : 2 * 25 < n) :
    Plain n (setA 25) (shape n 4 0 6) :=
  plain_of_free (Tl := listA 25) (B := 25) (memDA 25)
    (ps := [.tri 8 12 20,
      .tri 9 14 23,
      .tri 10 15 25,
      .tri 11 13 24,
      .quadH 16 17 18 19,
      .pair 21 22]) (by decide +kernel) hn

/-- D2, `t = 5`: `S_t = setA 28` as `shape n 5 1 2`. -/
theorem piD_5_12 {n : ℕ} [NeZero n] (hn : 2 * 28 < n) :
    Plain n (setA 28) (shape n 5 1 2) :=
  plain_of_free (Tl := listA 28) (B := 28) (memDA 28)
    (ps := [.tri 8 14 22,
      .tri 9 15 24,
      .tri 10 16 26,
      .tri 11 17 28,
      .tri 12 13 25,
      .quad 18 19 20 21,
      .pair 23 27]) (by decide +kernel) hn

/-- D2, `t = 5`: `S_t = setA 28` as `shape n 5 0 6`. -/
theorem piD_5_06 {n : ℕ} [NeZero n] (hn : 2 * 28 < n) :
    Plain n (setA 28) (shape n 5 0 6) :=
  plain_of_free (Tl := listA 28) (B := 28) (memDA 28)
    (ps := [.tri 8 14 22,
      .tri 9 15 24,
      .tri 10 16 26,
      .tri 11 17 28,
      .tri 12 13 25,
      .quadH 18 19 20 21,
      .pair 23 27]) (by decide +kernel) hn

/-- D2, `t = 6`: `S_t = setA 31` as `shape n 6 1 2`. -/
theorem piD_6_12 {n : ℕ} [NeZero n] (hn : 2 * 31 < n) :
    Plain n (setA 31) (shape n 6 1 2) :=
  plain_of_free (Tl := listA 31) (B := 31) (memDA 31)
    (ps := [.tri 8 16 24,
      .tri 9 17 26,
      .tri 10 18 28,
      .tri 11 19 30,
      .tri 12 13 25,
      .tri 14 15 29,
      .quad 20 21 22 23,
      .pair 27 31]) (by decide +kernel) hn

/-- D2, `t = 6`: `S_t = setA 31` as `shape n 6 0 6`. -/
theorem piD_6_06 {n : ℕ} [NeZero n] (hn : 2 * 31 < n) :
    Plain n (setA 31) (shape n 6 0 6) :=
  plain_of_free (Tl := listA 31) (B := 31) (memDA 31)
    (ps := [.tri 8 16 24,
      .tri 9 17 26,
      .tri 10 18 28,
      .tri 11 19 30,
      .tri 12 13 25,
      .tri 14 15 29,
      .quadH 20 21 22 23,
      .pair 27 31]) (by decide +kernel) hn

/-- D3, `t = 7`: `S_t = setA 32` as `shape n 7 1 0`. -/
theorem piD_7_10 {n : ℕ} [NeZero n] (hn : 2 * 32 < n) :
    Plain n (setA 32) (shape n 7 1 0) :=
  plain_of_free (Tl := listA 32) (B := 32) (memDA 32)
    (ps := [.tri 8 18 26,
      .tri 9 19 28,
      .tri 10 20 30,
      .tri 11 21 32,
      .tri 12 15 27,
      .tri 13 16 29,
      .tri 14 17 31,
      .quad 22 23 24 25]) (by decide +kernel) hn

/-- D3, `t = 7`: `S_t = setA 32` as `shape n 7 0 4`. -/
theorem piD_7_04 {n : ℕ} [NeZero n] (hn : 2 * 32 < n) :
    Plain n (setA 32) (shape n 7 0 4) :=
  plain_of_free (Tl := listA 32) (B := 32) (memDA 32)
    (ps := [.tri 8 18 26,
      .tri 9 19 28,
      .tri 10 20 30,
      .tri 11 21 32,
      .tri 12 15 27,
      .tri 13 16 29,
      .tri 14 17 31,
      .quadH 22 23 24 25]) (by decide +kernel) hn

/-- D3, `t = 8`: `S_t = setA 35` as `shape n 8 1 0`. -/
theorem piD_8_10 {n : ℕ} [NeZero n] (hn : 2 * 35 < n) :
    Plain n (setA 35) (shape n 8 1 0) :=
  plain_of_free (Tl := listA 35) (B := 35) (memDA 35)
    (ps := [.tri 8 16 24,
      .tri 9 20 29,
      .tri 10 21 31,
      .tri 11 22 33,
      .tri 12 23 35,
      .tri 13 17 30,
      .tri 14 18 32,
      .tri 15 19 34,
      .quad 25 26 27 28]) (by decide +kernel) hn

/-- D3, `t = 8`: `S_t = setA 35` as `shape n 8 0 4`. -/
theorem piD_8_04 {n : ℕ} [NeZero n] (hn : 2 * 35 < n) :
    Plain n (setA 35) (shape n 8 0 4) :=
  plain_of_free (Tl := listA 35) (B := 35) (memDA 35)
    (ps := [.tri 8 16 24,
      .tri 9 20 29,
      .tri 10 21 31,
      .tri 11 22 33,
      .tri 12 23 35,
      .tri 13 17 30,
      .tri 14 18 32,
      .tri 15 19 34,
      .quadH 25 26 27 28]) (by decide +kernel) hn

/-- D3, `t = 9`: `S_t = setB 38` as `shape n 9 1 0`. -/
theorem piD_9_10 {n : ℕ} [NeZero n] (hn : 2 * 39 < n) :
    Plain n (setB 38) (shape n 9 1 0) :=
  plain_of_free (Tl := listB 38) (B := 39) (memDB 38)
    (ps := [.tri 8 20 28,
      .tri 9 21 30,
      .tri 10 25 35,
      .tri 11 18 29,
      .tri 12 19 31,
      .tri 13 24 37,
      .tri 14 22 36,
      .tri 15 17 32,
      .tri 16 23 39,
      .quad 26 27 33 34]) (by decide +kernel) hn

/-- D3, `t = 9`: `S_t = setB 38` as `shape n 9 0 4`. -/
theorem piD_9_04 {n : ℕ} [NeZero n] (hn : 2 * 39 < n) :
    Plain n (setB 38) (shape n 9 0 4) :=
  plain_of_free (Tl := listB 38) (B := 39) (memDB 38)
    (ps := [.tri 8 20 28,
      .tri 9 21 30,
      .tri 10 25 35,
      .tri 11 18 29,
      .tri 12 19 31,
      .tri 13 24 37,
      .tri 14 22 36,
      .tri 15 17 32,
      .tri 16 23 39,
      .quadH 26 27 33 34]) (by decide +kernel) hn

/-- D3, `t = 10`: `S_t = setB 41` as `shape n 10 1 0`. -/
theorem piD_10_10 {n : ℕ} [NeZero n] (hn : 2 * 42 < n) :
    Plain n (setB 41) (shape n 10 1 0) :=
  plain_of_free (Tl := listB 41) (B := 42) (memDB 41)
    (ps := [.tri 8 22 30,
      .tri 9 23 32,
      .tri 10 24 34,
      .tri 11 25 36,
      .tri 12 21 33,
      .tri 13 18 31,
      .tri 14 26 40,
      .tri 15 27 42,
      .tri 16 19 35,
      .tri 17 20 37,
      .quad 28 29 38 39]) (by decide +kernel) hn

/-- D3, `t = 10`: `S_t = setB 41` as `shape n 10 0 4`. -/
theorem piD_10_04 {n : ℕ} [NeZero n] (hn : 2 * 42 < n) :
    Plain n (setB 41) (shape n 10 0 4) :=
  plain_of_free (Tl := listB 41) (B := 42) (memDB 41)
    (ps := [.tri 8 22 30,
      .tri 9 23 32,
      .tri 10 24 34,
      .tri 11 25 36,
      .tri 12 21 33,
      .tri 13 18 31,
      .tri 14 26 40,
      .tri 15 27 42,
      .tri 16 19 35,
      .tri 17 20 37,
      .quadH 28 29 38 39]) (by decide +kernel) hn

/-- D4, `t = 11`: `S_t = setA 42` as `shape n 11 0 2`. -/
theorem piD_11_02 {n : ℕ} [NeZero n] (hn : 2 * 42 < n) :
    Plain n (setA 42) (shape n 11 0 2) :=
  plain_of_free (Tl := listA 42) (B := 42) (memDA 42)
    (ps := [.tri 8 24 32,
      .tri 9 25 34,
      .tri 10 26 36,
      .tri 11 27 38,
      .tri 12 28 40,
      .tri 13 29 42,
      .tri 14 19 33,
      .tri 15 20 35,
      .tri 16 21 37,
      .tri 17 22 39,
      .tri 18 23 41,
      .pair 30 31]) (by decide +kernel) hn

/-- D4, `t = 12`: `S_t = setA 45` as `shape n 12 0 2`. -/
theorem piD_12_02 {n : ℕ} [NeZero n] (hn : 2 * 45 < n) :
    Plain n (setA 45) (shape n 12 0 2) :=
  plain_of_free (Tl := listA 45) (B := 45) (memDA 45)
    (ps := [.tri 8 26 34,
      .tri 9 27 36,
      .tri 10 28 38,
      .tri 11 24 35,
      .tri 12 29 41,
      .tri 13 30 43,
      .tri 14 31 45,
      .tri 15 18 33,
      .tri 16 21 37,
      .tri 17 23 40,
      .tri 19 25 44,
      .tri 20 22 42,
      .pair 32 39]) (by decide +kernel) hn

/-- D4, `t = 13`: `S_t = setA 48` as `shape n 13 0 2`. -/
theorem piD_13_02 {n : ℕ} [NeZero n] (hn : 2 * 48 < n) :
    Plain n (setA 48) (shape n 13 0 2) :=
  plain_of_free (Tl := listA 48) (B := 48) (memDA 48)
    (ps := [.tri 8 26 34,
      .tri 9 27 36,
      .tri 10 28 38,
      .tri 11 29 40,
      .tri 12 30 42,
      .tri 13 31 44,
      .tri 14 32 46,
      .tri 15 33 48,
      .tri 16 21 37,
      .tri 17 22 39,
      .tri 18 23 41,
      .tri 19 24 43,
      .tri 20 25 45,
      .pair 35 47]) (by decide +kernel) hn

/-- D4, `t = 14`: `S_t = setA 51` as `shape n 14 0 2`. -/
theorem piD_14_02 {n : ℕ} [NeZero n] (hn : 2 * 51 < n) :
    Plain n (setA 51) (shape n 14 0 2) :=
  plain_of_free (Tl := listA 51) (B := 51) (memDA 51)
    (ps := [.tri 8 28 36,
      .tri 9 29 38,
      .tri 10 30 40,
      .tri 11 31 42,
      .tri 12 32 44,
      .tri 13 33 46,
      .tri 14 34 48,
      .tri 15 35 50,
      .tri 16 23 39,
      .tri 17 24 41,
      .tri 18 19 37,
      .tri 20 25 45,
      .tri 21 26 47,
      .tri 22 27 49,
      .pair 43 51]) (by decide +kernel) hn

end KS34
end Alspach
