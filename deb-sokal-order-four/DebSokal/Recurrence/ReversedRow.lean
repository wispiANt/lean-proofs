module

public import DebSokal.Recurrence.PositiveRows

/-!
# Reading a row from right to left

For row `k + n` the reversed coordinate `i` selects column `n - i`. The enclosing array
will enforce the range of this natural-number subtraction.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Peel
open Triangles

def row (s : ℝ) (k n i : ℕ) := a s (k+n) (n-i)

end DebSokal.Peel
