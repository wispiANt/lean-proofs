module

public import From103
public import Range63
public import Range67
public import Range72
public import Range78
public import Range85
public import Range93

@[expose] public section

namespace AllColours

theorem unequal_from_63 {r : ℕ} (hr : 63 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  by_cases h63 : r < 67
  · exact Bounded.range63 (by omega) (by omega) s
  by_cases h67 : r < 72
  · exact Bounded.range67 (by omega) (by omega) s
  by_cases h72 : r < 78
  · exact Bounded.range72 (by omega) (by omega) s
  by_cases h78 : r < 85
  · exact Bounded.range78 (by omega) (by omega) s
  by_cases h85 : r < 93
  · exact Bounded.range85 (by omega) (by omega) s
  by_cases h93 : r < 103
  · exact Bounded.range93 (by omega) (by omega) s
  exact unequal_from_103 (by omega) s

theorem of_below_63
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 63 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_bounded equal
  intro r hr _ a b s
  rcases lt_or_ge r 63 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_63 h s

end AllColours
