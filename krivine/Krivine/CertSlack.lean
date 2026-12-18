module
public import Krivine.CertRec
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Krivine.Cert
open Expr
noncomputable section

def D := times (plus (lit 1) u) (plus (lit 1) v)

def dpow : ℕ → Expr
| 0 => lit 1
| i+1 => times (dpow i) D

def denom (n : ℕ) := if n = 2 then 30 else 2*(2*n+1)*n*(n-1)

def allowance (n : ℕ) : Expr :=
  plus (times (lit (denom n)) (dpow n))
    (times (lit (2*n+1).factorial) (plus (dpow n) (neg (dpow (n-1)))))

def cost (n : ℕ) : Expr := times (lit (denom n)) (A n 0)

/-- Avoid padding the innermost polynomial with an extra power of the variable. -/
def line : List ℕ → Expr
| [] => lit 0
| a::l => if l.isEmpty then lit a else plus (lit a) (times u (line l))

def grid : List (List ℕ) → Expr
| [] => lit 0
| a::l => plus (line a) (times v (grid l))

def Bound (n : ℕ) := ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
  (denom n : ℝ) * |val x y (A n 0)| ≤
    (denom n : ℝ) * ((1+x)*(1+y))^n +
    ((2*n+1).factorial : ℝ) * (((1+x)*(1+y))^n - ((1+x)*(1+y))^(n-1))

def Check (n : ℕ) (hi lo : List (List ℕ)) : Prop :=
  valid (plus (allowance n) (neg (cost n))) (grid hi) ∧
  valid (plus (allowance n) (cost n)) (grid lo)

instance (n : ℕ) (hi lo : List (List ℕ)) : Decidable (Check n hi lo) := by
  unfold Check valid
  infer_instance

theorem grid_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (l : List (List ℕ)) :
    0 ≤ val x y (grid l) := by
  have hl (a : List ℕ) : 0 ≤ val x y (line a) := by
    induction a with
    | nil => simp [line, val]
    | cons a l ih =>
      rw [line]
      split
      · rw [val]; positivity
      · simp only [val]; positivity
  induction l with
  | nil => simp [grid, val]
  | cons a l ih =>
    rw [grid, val, val, val]
    exact add_nonneg (hl a) (mul_nonneg hy ih)

theorem val_dpow (x y : ℝ) (n : ℕ) :
    val x y (dpow n) = ((1+x)*(1+y))^n := by
  induction n with
  | zero => simp [dpow, val]
  | succ n ih => simp [dpow, val, D, ih, pow_succ]

theorem checked (n : ℕ) (hi lo : List (List ℕ)) (h : Check n hi lo) : Bound n := by
  intro x y hx hy
  have hhi := grid_nonneg hx hy hi
  have hlo := grid_nonneg hx hy lo
  rw [← valid_eval h.1] at hhi
  rw [← valid_eval h.2] at hlo
  simp only [allowance, cost, val, val_dpow] at hhi hlo
  rcases le_total 0 (val x y (A n 0)) with ha | ha
  · rw [abs_of_nonneg ha, sub_eq_add_neg]; linarith
  · rw [abs_of_nonpos ha, sub_eq_add_neg, mul_neg]; linarith

end
end Krivine.Cert
