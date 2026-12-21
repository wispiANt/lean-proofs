module

public import DebSokal.Recurrence.ReversedRow

/-!
# Zero extension of the reversed rows

Use reversed coordinates only for `j ≤ n`. Explicit zeros beyond the diagonal prevent
truncated subtraction from repeating the first coefficient.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Peel
open Triangles

def original (s : ℝ) (k : ℕ) : Array2 := fun n j =>
  if j ≤ n then row s k n j else 0

end DebSokal.Peel
