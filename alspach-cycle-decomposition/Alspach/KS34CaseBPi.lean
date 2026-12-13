module

public import Alspach.KS34CaseBCore

@[expose] public section

/-! # KS34: V §7.2 Case B1 (`π_t`, both readings of `Q`) and B2 (`t` triples + `R`).

Generated from V's tables; `n`-free certificates (`plain_of_free`). -/

namespace Alspach
namespace KS34

/-- B1 `π_1`, `Q = {8, 9, 10, 11}` read as a difference quadruple. -/
theorem piB1_1q {n : ℕ} [NeZero n] (hn : 2 * (12) < n) :
    Plain n (insert 5 (Finset.Icc 7 12)) (shape n 1 1 0) :=
  plain_of_free (fun x => memF1 12 x) (B := 12)
    (ps := [.tri 5 7 12, .quad 8 9 10 11])
    (by decide +kernel) hn

/-- B1 `π_1`, `Q = {8, 9, 10, 11}` read as two coprime pairs (4 Hamilton cycles). -/
theorem piB1_1h {n : ℕ} [NeZero n] (hn : 2 * (12) < n) :
    Plain n (insert 5 (Finset.Icc 7 12)) (shape n 1 0 4) :=
  plain_of_free (fun x => memF1 12 x) (B := 12)
    (ps := [.tri 5 7 12, .quadH 8 9 10 11])
    (by decide +kernel) hn

/-- B1 `π_2`, `Q = {10, 11, 12, 13}` read as a difference quadruple. -/
theorem piB1_2q {n : ℕ} [NeZero n] (hn : 2 * (15) < n) :
    Plain n (insert 5 (Finset.Icc 7 15)) (shape n 2 1 0) :=
  plain_of_free (fun x => memF1 15 x) (B := 15)
    (ps := [.tri 5 9 14, .tri 7 8 15, .quad 10 11 12 13])
    (by decide +kernel) hn

/-- B1 `π_2`, `Q = {10, 11, 12, 13}` read as two coprime pairs (4 Hamilton cycles). -/
theorem piB1_2h {n : ℕ} [NeZero n] (hn : 2 * (15) < n) :
    Plain n (insert 5 (Finset.Icc 7 15)) (shape n 2 0 4) :=
  plain_of_free (fun x => memF1 15 x) (B := 15)
    (ps := [.tri 5 9 14, .tri 7 8 15, .quadH 10 11 12 13])
    (by decide +kernel) hn

/-- B1 `π_3`, `Q = {12, 13, 15, 16}` read as a difference quadruple. -/
theorem piB1_3q {n : ℕ} [NeZero n] (hn : 2 * (17 + 2) < n) :
    Plain n (insert (17 + 2) (insert 5 (Finset.Icc 7 17))) (shape n 3 1 0) :=
  plain_of_free (fun x => memF2 17 x) (B := 17 + 2)
    (ps := [.tri 5 9 14, .tri 7 10 17, .tri 8 11 19, .quad 12 13 15 16])
    (by decide +kernel) hn

/-- B1 `π_3`, `Q = {12, 13, 15, 16}` read as two coprime pairs (4 Hamilton cycles). -/
theorem piB1_3h {n : ℕ} [NeZero n] (hn : 2 * (17 + 2) < n) :
    Plain n (insert (17 + 2) (insert 5 (Finset.Icc 7 17))) (shape n 3 0 4) :=
  plain_of_free (fun x => memF2 17 x) (B := 17 + 2)
    (ps := [.tri 5 9 14, .tri 7 10 17, .tri 8 11 19, .quadH 12 13 15 16])
    (by decide +kernel) hn

/-- B1 `π_4`, `Q = {15, 16, 17, 18}` read as a difference quadruple. -/
theorem piB1_4q {n : ℕ} [NeZero n] (hn : 2 * (20 + 2) < n) :
    Plain n (insert (20 + 2) (insert 5 (Finset.Icc 7 20))) (shape n 4 1 0) :=
  plain_of_free (fun x => memF2 20 x) (B := 20 + 2)
    (ps := [.tri 5 9 14, .tri 7 13 20, .tri 8 11 19, .tri 10 12 22, .quad 15 16 17 18])
    (by decide +kernel) hn

/-- B1 `π_4`, `Q = {15, 16, 17, 18}` read as two coprime pairs (4 Hamilton cycles). -/
theorem piB1_4h {n : ℕ} [NeZero n] (hn : 2 * (20 + 2) < n) :
    Plain n (insert (20 + 2) (insert 5 (Finset.Icc 7 20))) (shape n 4 0 4) :=
  plain_of_free (fun x => memF2 20 x) (B := 20 + 2)
    (ps := [.tri 5 9 14, .tri 7 13 20, .tri 8 11 19, .tri 10 12 22, .quadH 15 16 17 18])
    (by decide +kernel) hn

/-- B1 `π_5`, `Q = {16, 17, 21, 22}` read as a difference quadruple. -/
theorem piB1_5q {n : ℕ} [NeZero n] (hn : 2 * (24) < n) :
    Plain n (insert 5 (Finset.Icc 7 24)) (shape n 5 1 0) :=
  plain_of_free (fun x => memF1 24 x) (B := 24)
    (ps := [.tri 5 14 19, .tri 7 13 20, .tri 8 10 18, .tri 9 15 24, .tri 11 12 23, .quad 16 17 21 22])
    (by decide +kernel) hn

/-- B1 `π_5`, `Q = {16, 17, 21, 22}` read as two coprime pairs (4 Hamilton cycles). -/
theorem piB1_5h {n : ℕ} [NeZero n] (hn : 2 * (24) < n) :
    Plain n (insert 5 (Finset.Icc 7 24)) (shape n 5 0 4) :=
  plain_of_free (fun x => memF1 24 x) (B := 24)
    (ps := [.tri 5 14 19, .tri 7 13 20, .tri 8 10 18, .tri 9 15 24, .tri 11 12 23, .quadH 16 17 21 22])
    (by decide +kernel) hn

/-- B1 `π_6`, `Q = {18, 19, 25, 26}` read as a difference quadruple. -/
theorem piB1_6q {n : ℕ} [NeZero n] (hn : 2 * (27) < n) :
    Plain n (insert 5 (Finset.Icc 7 27)) (shape n 6 1 0) :=
  plain_of_free (fun x => memF1 27 x) (B := 27)
    (ps := [.tri 5 15 20, .tri 7 16 23, .tri 8 14 22, .tri 9 12 21, .tri 10 17 27, .tri 11 13 24, .quad 18 19 25 26])
    (by decide +kernel) hn

/-- B1 `π_6`, `Q = {18, 19, 25, 26}` read as two coprime pairs (4 Hamilton cycles). -/
theorem piB1_6h {n : ℕ} [NeZero n] (hn : 2 * (27) < n) :
    Plain n (insert 5 (Finset.Icc 7 27)) (shape n 6 0 4) :=
  plain_of_free (fun x => memF1 27 x) (B := 27)
    (ps := [.tri 5 15 20, .tri 7 16 23, .tri 8 14 22, .tri 9 12 21, .tri 10 17 27, .tri 11 13 24, .quadH 18 19 25 26])
    (by decide +kernel) hn

/-- B2, `t = 7`: 7 triples and the coprime pair `R = {19, 21}`. -/
theorem trB2_7 {n : ℕ} [NeZero n] (hn : 2 * (28) < n) :
    Plain n (insert 5 (Finset.Icc 7 28)) (shape n 7 0 2) :=
  plain_of_free (fun x => memF1 28 x) (B := 28)
    (ps := [.tri 5 17 22, .tri 7 16 23, .tri 8 20 28, .tri 9 18 27, .tri 10 14 24, .tri 11 15 26, .tri 12 13 25, .pair 19 21])
    (by decide +kernel) hn

/-- B2, `t = 8`: 8 triples and the coprime pair `R = {23, 27}`. -/
theorem trB2_8 {n : ℕ} [NeZero n] (hn : 2 * (31) < n) :
    Plain n (insert 5 (Finset.Icc 7 31)) (shape n 8 0 2) :=
  plain_of_free (fun x => memF1 31 x) (B := 31)
    (ps := [.tri 5 17 22, .tri 7 19 26, .tri 8 16 24, .tri 9 20 29, .tri 10 21 31, .tri 11 14 25, .tri 12 18 30, .tri 13 15 28, .pair 23 27])
    (by decide +kernel) hn

/-- B2, `t = 9`: 9 triples and the coprime pair `R = {25, 34}`. -/
theorem trB2_9 {n : ℕ} [NeZero n] (hn : 2 * (34) < n) :
    Plain n (insert 5 (Finset.Icc 7 34)) (shape n 9 0 2) :=
  plain_of_free (fun x => memF1 34 x) (B := 34)
    (ps := [.tri 5 19 24, .tri 7 20 27, .tri 8 21 29, .tri 9 22 31, .tri 10 23 33, .tri 11 15 26, .tri 12 16 28, .tri 13 17 30, .tri 14 18 32, .pair 25 34])
    (by decide +kernel) hn

/-- B2, `t = 10`: 10 triples and the coprime pair `R = {32, 37}`. -/
theorem trB2_10 {n : ℕ} [NeZero n] (hn : 2 * (37) < n) :
    Plain n (insert 5 (Finset.Icc 7 37)) (shape n 10 0 2) :=
  plain_of_free (fun x => memF1 37 x) (B := 37)
    (ps := [.tri 5 21 26, .tri 7 22 29, .tri 8 23 31, .tri 9 24 33, .tri 10 25 35, .tri 11 17 28, .tri 12 18 30, .tri 13 14 27, .tri 15 19 34, .tri 16 20 36, .pair 32 37])
    (by decide +kernel) hn

end KS34
end Alspach
