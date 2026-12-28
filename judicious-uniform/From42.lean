module

public import From50
public import Range42
public import Range44
public import Range46
public import Range48

@[expose] public section

namespace AllColours

theorem unequal_from_42 {r : ℕ} (hr : 42 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  by_cases h42 : r < 44
  · exact Bounded.range42 (by omega) (by omega) s
  by_cases h44 : r < 46
  · exact Bounded.range44 (by omega) (by omega) s
  by_cases h46 : r < 48
  · exact Bounded.range46 (by omega) (by omega) s
  by_cases h48 : r < 50
  · exact Bounded.range48 (by omega) (by omega) s
  exact unequal_from_50 (by omega) s

theorem of_below_42
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 42 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_bounded equal
  intro r hr _ a b s
  rcases lt_or_ge r 42 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_42 h s

end AllColours
