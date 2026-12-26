module

public import Mathlib.Data.Nat.Basic

@[expose] public section


namespace ChanPak

/-- Sum of the Euclidean quotients, including the final exact division. -/
def quotientSum (N b : ℕ) : ℕ :=
  if _h : b = 0 then 0 else N / b + quotientSum b (N % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

@[simp] theorem quotientSum_zero (N : ℕ) : quotientSum N 0 = 0 := by
  rw [quotientSum, dite_eq_left rfl]

theorem quotientSum_step (N b : ℕ) (hb : 0 < b) :
    quotientSum N b = N / b + quotientSum b (N % b) := by
  rw [quotientSum, dite_eq_right (Nat.ne_of_gt hb)]

end ChanPak
