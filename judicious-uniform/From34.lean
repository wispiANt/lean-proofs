module

public import From36
public import Range34
public import Range35

@[expose] public section

namespace AllColours

theorem unequal_from_34 {r : ℕ} (hr : 34 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  by_cases h34 : r < 35
  · exact Bounded.range34 (by omega) (by omega) s
  by_cases h35 : r < 36
  · exact Bounded.range35 (by omega) (by omega) s
  exact unequal_from_36 (by omega) s

theorem of_below_34
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 34 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_bounded equal
  intro r hr _ a b s
  rcases lt_or_ge r 34 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_34 h s

end AllColours
