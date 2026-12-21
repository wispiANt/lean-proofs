module

public import DebSokal.Recurrence.Triangular

/-!
# Leading coefficient of a reversed row

The diagonal at offset zero is exactly one because reversal puts the constant coefficient
of the shifted recurrence last.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Translate
open Triangles Peel Finset

lemma monic (s : ℝ) (n : ℕ) : original s 0 n n = 1 := by
  simp [original,row,a_first]

end DebSokal.Translate
