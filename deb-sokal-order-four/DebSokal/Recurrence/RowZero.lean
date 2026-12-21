module

public import DebSokal.Recurrence.Eulerian

/-!
# The source convention for row zero

Deb and Sokal retain the initial unit row in the shifted reversal. All positive-index rows
agree with the literal reversal.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three
open Triangles

def corrected (u : ℝ) (n k : ℕ) : ℝ :=
  if n = 0 then (if k = 0 then 1 else 0) else Deb.rev (Deb.E u) n k

end DebSokal.Three
