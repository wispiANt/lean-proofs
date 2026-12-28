module

public import From39
public import Range36
public import Range37
public import Range38

@[expose] public section

namespace AllColours

theorem unequal_from_36 {r : ℕ} (hr : 36 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  by_cases h36 : r < 37
  · exact Bounded.range36 (by omega) (by omega) s
  by_cases h37 : r < 38
  · exact Bounded.range37 (by omega) (by omega) s
  by_cases h38 : r < 39
  · exact Bounded.range38 (by omega) (by omega) s
  exact unequal_from_39 (by omega) s

theorem of_below_36
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 36 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_bounded equal
  intro r hr _ a b s
  rcases lt_or_ge r 36 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_36 h s

end AllColours
