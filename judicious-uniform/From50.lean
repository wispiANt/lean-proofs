module

public import From63
public import Range50
public import Range53
public import Range56
public import Range59

@[expose] public section

namespace AllColours

theorem unequal_from_50 {r : ℕ} (hr : 50 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  by_cases h50 : r < 53
  · exact Bounded.range50 (by omega) (by omega) s
  by_cases h53 : r < 56
  · exact Bounded.range53 (by omega) (by omega) s
  by_cases h56 : r < 59
  · exact Bounded.range56 (by omega) (by omega) s
  by_cases h59 : r < 63
  · exact Bounded.range59 (by omega) (by omega) s
  exact unequal_from_63 (by omega) s

theorem of_below_50
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 50 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_bounded equal
  intro r hr _ a b s
  rcases lt_or_ge r 50 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_50 h s

end AllColours
