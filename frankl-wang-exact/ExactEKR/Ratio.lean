module
public import ExactEKR.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace ExactEKR
open Finset Nat

/-- Compare a prescribed omission pattern to the star after clearing denominators.
Here x counts omissions and y counts retained points outside the star core. -/
theorem trace_ratio {x y h i : ℕ} (hi : i ≤ h) (hx : i ≤ x) (hy : h-i ≤ y) :
    choose (x+y-h) (x-i) * (x+y).descFactorial h =
      choose (x+y) y * x.descFactorial i * y.descFactorial (h-i) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (factorial_pos (x-i)) (factorial_pos (y-(h-i))))
  have a := choose_mul_factorial_mul_factorial (show x-i ≤ x+y-h by omega)
  rw [show x+y-h-(x-i) = y-(h-i) by omega] at a
  have b := choose_mul_factorial_mul_factorial (show y ≤ x+y by omega)
  rw [Nat.add_sub_cancel] at b
  calc
    _ = (choose (x+y-h) (x-i) * (x-i)! * (y-(h-i))!) * (x+y).descFactorial h := by ac_rfl
    _ = (x+y)! := by rw [a, factorial_mul_descFactorial (by omega)]
    _ = choose (x+y) y * ((y-(h-i))! * y.descFactorial (h-i)) *
        ((x-i)! * x.descFactorial i) := by
      rw [factorial_mul_descFactorial hy, factorial_mul_descFactorial hx, b]
    _ = _ := by ac_rfl

def weight (x y t h s : ℕ) :=
  ∑ i ∈ range (s+1), (t+h).choose i * x.descFactorial i * y.descFactorial (h-i)

theorem first_weight : weight 173 849 4 6 1 < descFactorial 1022 6 := by
  simp only [weight, sum_range_succ, sum_range_zero]
  decide

theorem second_weight : descFactorial 1022 12 < weight 173 849 4 12 2 := by
  simp only [weight, sum_range_succ, sum_range_zero]
  decide

end ExactEKR
