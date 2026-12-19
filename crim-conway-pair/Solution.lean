module

public import Q4

public section

/-!
# Proved solution

Comparator checks that each target has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. `Crim.question_four`, `Crim.even_one`,
the count theorems, `Crim.encode`, `Crim.decode` and `Crim.length_boundary` are proved in the
library (`Q4/Classification.lean`, `Q4/Counts.lean`, `Q4.lean` and `Crim.lean`). The three
theorems below restate `Crim.conjecture_one`, `Crim.classification` and `Crim.isLosing_iff`
from `Crim.lean`.
-/

namespace Crim

/-- **Conjecture 1.** Every losing partition has even (Dyson) rank. -/
theorem conjecture1 {p} (h : Partition p) (loss : Losing p) : 2 ∣ dyson p := by
  exact conjecture_one h loss

/-- On valid words, losing implies even length. Removing an even-length initial F or final G
from an even word flips the outcome when the remainder is valid. -/
theorem losing_rules (w : Word) (h : Valid w) : Rules w := by
  exact classification w h

/-- Complete normal-play classification: the boundary scan `isLosing` decides every partition. -/
theorem isLosing_correct {p} (h : Partition p) : isLosing p = true ↔ Losing p := by
  exact isLosing_iff h

end Crim
