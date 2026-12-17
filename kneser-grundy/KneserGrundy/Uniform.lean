module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace KneserGrundy

/-- The common-completion budget for one pair, including disjoint pairs. -/
theorem completion_budget {r n : ℕ} (hr : 4 ≤ r) (hn : 4*r+2 ≤ n) :
    (r+r).choose r < (n-1-2*r).choose (r-1) := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose (r-1) (show r+r+1 ≤ n-1-2*r by omega))
  have h := Nat.choose_succ_right_eq (r+r) (r-1)
  rw [show r-1+1 = r by omega, show r+r-(r-1) = r+1 by omega] at h
  have h' := Nat.choose_mul_succ_eq (r+r) (r-1)
  rw [show r+r+1-(r-1) = r+2 by omega] at h'
  have hpos := Nat.choose_pos (show r ≤ r+r by omega)
  have hdiff : (r+1)*(r+2) < r*(r+r+1) := by nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a := (r+1)*(r+2))
  calc
    _ < (r+r).choose r * (r*(r+r+1)) := Nat.mul_lt_mul_of_pos_left hdiff hpos
    _ = (r+r+1).choose (r-1) * ((r+1)*(r+2)) := by
      rw [← mul_assoc, h, mul_right_comm, h']
      ring

end KneserGrundy
