module

public import Spanning.EulerBudget

@[expose] public section
namespace Spanning.Euler

def allocation : Nat → Nat
  | 3 => 100
  | 4 => 650
  | 5 => 30
  | 6 => 5
  | 7 => 3
  | 8 => 5
  | 9 => 30
  | _ => 0

/-- Evaluate each coefficient by a single chain of exact divisions. -/
def chooseFast : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, a+1 => (n+1)*chooseFast n a / (a+1)

theorem chooseFast_eq (n a : Nat) : binom n a = chooseFast n a := by
  induction n generalizing a with
  | zero => cases a <;> simp [binom,chooseFast]
  | succ n ih =>
    cases a with
    | zero => rw [binom_zero,chooseFast]
    | succ a =>
      rw [chooseFast,← ih,← binom_succ_succ,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

def middleFast : Nat → Nat
  | 0 => 1
  | h+1 => 2*(2*h+1)*middleFast h / (h+1)

theorem middleFast_eq (h : Nat) : central h = middleFast h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [middleFast,← ih,← central_succ,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

theorem budget_base {a : Nat} (lo : 3 ≤ a) (hi : a ≤ 9) :
    1000 * top 18 a ≤ allocation a * bottom 18 a := by
  unfold top bottom
  rw [chooseFast_eq,middleFast_eq]
  have cases : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem budget_ten : 1000 * top 19 10 ≤ 10 * bottom 19 10 := by
  unfold top bottom
  rw [chooseFast_eq,middleFast_eq]
  decide +kernel

end Spanning.Euler
