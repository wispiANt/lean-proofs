module
public import Krivine.CertBridge
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace Krivine.Cert
open Expr
open Finset (range sum_congr sum_range_succ prod_range_succ sum_range_succ' mem_range)
noncomputable section

/-- A finite sum as a syntax tree with no dependence on quotient reduction. -/
def sigma (f : ℕ → Expr) : ℕ → Expr
| 0 => lit 0
| k+1 => plus (sigma f k) (f k)

def P : ℕ → Expr
| 0 => lit 1
| i+1 => times (times (P i) (plus (lit (1+2*i)) (times (lit (2*i)) u)))
    (plus (lit (1+2*i)) (times (lit (2*i)) v))

def comb (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)

/-- The row index is shifted by one, so column 0 represents A_{1,n}. -/
abbrev Table := ℕ → ℕ → Expr

def start (p : Table) (m : ℕ) : Expr :=
  neg (sigma (fun i => times (P (i+1)) (p (m-i) (2*(i+1)))) (m+1))

def row (p : Table) (m : ℕ) : ℕ → Expr
| 0 => start p m
| r+1 => plus (row p m r) (sigma (fun j =>
    times (times (lit (comb (r+1+2*(m+1)) (2*(j+1))))
      (if j = m then start p m else p (j+1) 0))
      (p (m-j) r)) (m+1))

def table : ℕ → Table
| 0 => fun _ _ => lit 1
| m+1 => fun n => if n = m+1 then row (table m) m else table m n

def A (n r : ℕ) := table n n r

theorem table_eq (n m : ℕ) (h : n ≤ m) (r : ℕ) : table m n r = A n r := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => simp only [table, ite_eq_right (show n ≠ m+1 by omega), ih]

theorem A_eq (m r : ℕ) : A (m+1) r = row (table m) m r := by
  simp only [A, table, ite_true]

variable {R : Type*} [CommRing R] (x y : R)

theorem val_sigma (f : ℕ → Expr) (n : ℕ) :
    val x y (sigma f n) = ∑ i ∈ range n, val x y (f i) := by
  induction n with
  | zero => simp [sigma, val]
  | succ n ih => rw [sigma, val, ih, sum_range_succ]

theorem val_P (n : ℕ) : val x y (P n) =
    ∏ i ∈ range n, ((1+2*(i:R)+2*i*x) * (1+2*(i:R)+2*i*y)) := by
  induction n with
  | zero => simp [P, val]
  | succ n ih =>
    rw [P, prod_range_succ]
    simp only [val, ih, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_assoc]

theorem val_A_zero (r : ℕ) : val x y (A 0 r) = 1 := by
  simp [A, table, val]

theorem val_A_first (m : ℕ) :
    val x y (A (m+1) 0) =
    -∑ i ∈ range (m+1), val x y (P (i+1)) * val x y (A (m-i) (2*(i+1))) := by
  rw [A_eq, row, start, val, val_sigma]
  congr 1
  exact sum_congr rfl fun i _ => by rw [val, table_eq _ _ (Nat.sub_le _ _)]

theorem val_A_succ (m r : ℕ) :
    val x y (A (m+1) (r+1)) =
    ∑ j ∈ range (m+2), ((r+1+2*(m+1)).choose (2*j) : R) *
      val x y (A j 0) * val x y (A (m+1-j) r) := by
  rw [sum_range_succ', A_eq, row, val, val_sigma, add_comm]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have h : (if j = m then start (table m) m else table m (j+1) 0) = A (j+1) 0 := by
      split
      · subst j; rw [A_eq, row]
      · exact table_eq _ _ (by omega) _
    rw [val, val, val, h, table_eq _ _ (Nat.sub_le _ _), Nat.add_sub_add_right,
      comb, Nat.choose_eq_factorial_div_factorial (by omega)]
  · simp [val_A_zero, A_eq]

end
end Krivine.Cert
