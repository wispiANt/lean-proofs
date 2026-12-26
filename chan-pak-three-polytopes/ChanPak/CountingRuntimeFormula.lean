module

public import ChanPak.Counting3DM
public import ChanPak.CountingRuntimeRat

import all PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import all PaperLib.Computability.Complexity.Partition
import all PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

@[expose] public section


/-! Cost of the factors in the Lagrange reconstruction. -/
open Computability PaperLib.Computability Polynomial
namespace ChanPak.Counting.Runtime
local notation "PT" => ComputableInPolyTime
local notation "U" => unaryUnit
variable {α Γ : Type} {ea : α → List Γ} [Finite Γ]
variable {n k t : α → ℕ}

theorem up (hn : PT ea U n) : PT (encodeProdList ea U) U (fun p => n p.1) :=
  (computableInPolyTime_fst ea U).comp hn

theorem idx : PT (encodeProdList ea U) U (fun p => p.2) :=
  computableInPolyTime_snd ea U

theorem lit (n : ℕ) : PT ea U (fun _ => n) := computableInPolyTime_const ea U n

theorem prodExcept (hn : PT ea U n) (ht : PT ea U t)
    {r : α × ℕ → ℚ} (hr : QR (encodeProdList ea U) r) :
    QR ea (fun x => ∏ i ∈ (Finset.range (n x)).erase (t x), r (x,i)) := by
  refine (QR.prod hn (QR.branch (polyTime_eq idx (up ht)) (QR.const 1) hr)).congr fun x => ?_
  rw [← Finset.filter_ne', Finset.prod_filter]
  simp [ite_not]

theorem factorial (hn : PT ea U n) : QR ea (fun x => ((n x).factorial : ℚ)) := by
  refine (QR.prod hn (QR.unary (polyTime_add idx (lit 1)))).congr fun x => ?_
  generalize n x = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

theorem basisVal (hn : PT ea U n) (ht : PT ea U t) :
    QR ea (fun x => (Lagrange.basis (Finset.range (n x)) (fun i : ℕ => (i : ℚ))
      (t x)).eval pole) := by
  refine (prodExcept hn ht (((QR.unary (up ht)).sub (QR.unary idx)).inv.mul
    ((QR.const pole).sub (QR.unary idx)))).congr fun x => ?_
  simp [Lagrange.basis, Lagrange.basisDivisor, eval_prod]

private theorem den_eq (b n : ℕ) (x : ℚ) :
    (den b n).eval x =
      ∏ j ∈ Finset.range n, ∏ c ∈ Finset.range (b+1), ((↑(j+1 : ℕ) : ℚ) + c*x) := by
  induction n with
  | zero => simp [den]
  | succ n ih =>
    rw [den, eval_mul, ih, Finset.prod_range_succ _ n, mul_comm, eval_prod]
    simp [lin]

theorem denVal (hk : PT ea U k) (hn : PT ea U n) (ht : PT ea U t) :
    QR ea (fun x => (den (k x) (n x)).eval (t x : ℚ)) := by
  refine (QR.prod hn (QR.prod (polyTime_add (up hk) (lit 1))
    ((QR.unary (polyTime_add (up idx) (lit 1))).add
      ((QR.unary idx).mul (QR.unary (up (up ht))))))).congr fun x => ?_
  exact (den_eq (k x) (n x) (t x : ℚ)).symm

private theorem scale_eq (k n : ℕ) :
    scale k n = ∏ j ∈ Finset.range n,
      (cut (3*k) (j+1) (3*min (j+1) k)).eval pole *
      (if j+1 ≤ k then (↑(j+1 : ℕ) : ℚ) else ↑(j+1-k : ℕ)) := by
  induction n with
  | zero => simp [scale]
  | succ n ih => rw [scale, ih, Finset.prod_range_succ, mul_comm]

theorem cutVal (hk : PT ea U k) (hn : PT ea U n) (ht : PT ea U t) :
    QR ea (fun x => (cut (k x) (n x) (t x)).eval pole) := by
  refine (prodExcept (polyTime_add hk (lit 1)) ht ((QR.unary (up hn)).add
    ((QR.unary idx).mul (QR.const pole)))).congr fun x => ?_
  simp [cut, eval_prod, lin]

theorem scaleVal (hk : PT ea U k) (hn : PT ea U n) :
    QR ea (fun x => scale (k x) (n x)) := by
  have hj := polyTime_add (idx (ea := ea)) (lit 1)
  have hc := polyTime_le hj (up hk)
  have hm : PT (encodeProdList ea U) U (fun p => min (p.2+1) (k p.1)) :=
    (hc.ite hj (up hk)).of_eq fun p => by simp [min_def]
  refine (QR.prod hn ((cutVal (polyTime_mul (lit 3) (up hk)) hj
    (polyTime_mul (lit 3) hm)).mul
    (QR.branch hc (QR.unary hj) (QR.unary (polyTime_sub hj (up hk)))))).congr fun x => ?_
  simp [scale_eq]

end ChanPak.Counting.Runtime
