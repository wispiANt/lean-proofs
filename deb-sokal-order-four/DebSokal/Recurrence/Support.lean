module

public import DebSokal.Recurrence.PositiveRows

/-!
# Support of the shifted recurrence

Each row begins with one and vanishes past its row index. Reversal turns the first
identity into a unit diagonal.
-/

@[expose] public section

noncomputable section
namespace DebSokal
variable {s : ℝ}

theorem a_zero (s : ℝ) {n j : ℕ} (hj : n < j) : a s n j = 0 := by
  induction n generalizing j with
  | zero => simp [a, Nat.ne_of_gt hj]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [a, ih (by omega), ih (by omega)]; ring

theorem a_first (s : ℝ) (n : ℕ) : a s n 0 = 1 := by cases n <;> simp [a]

end DebSokal
