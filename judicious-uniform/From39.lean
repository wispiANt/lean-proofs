module

public import From42
public import Range39
public import Range40
public import Range41

@[expose] public section

namespace AllColours

theorem unequal_from_39 {r : ℕ} (hr : 39 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  by_cases h39 : r < 40
  · exact Bounded.range39 (by omega) (by omega) s
  by_cases h40 : r < 41
  · exact Bounded.range40 (by omega) (by omega) s
  by_cases h41 : r < 42
  · exact Bounded.range41 (by omega) (by omega) s
  exact unequal_from_42 (by omega) s

theorem of_below_39
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 39 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_bounded equal
  intro r hr _ a b s
  rcases lt_or_ge r 39 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_39 h s

end AllColours
