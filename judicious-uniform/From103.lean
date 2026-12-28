module

public import From240
public import Range103
public import Range115
public import Range130
public import Range150
public import Range175
public import Range205

@[expose] public section

namespace AllColours

theorem unequal_from_103 {r : ℕ} (hr : 103 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  by_cases h103 : r < 115
  · exact Bounded.range103 (by omega) (by omega) s
  by_cases h115 : r < 130
  · exact Bounded.range115 (by omega) (by omega) s
  by_cases h130 : r < 150
  · exact Bounded.range130 (by omega) (by omega) s
  by_cases h150 : r < 175
  · exact Bounded.range150 (by omega) (by omega) s
  by_cases h175 : r < 205
  · exact Bounded.range175 (by omega) (by omega) s
  by_cases h205 : r < 240
  · exact Bounded.range205 (by omega) (by omega) s
  exact unequal_from_240 (by omega) s

theorem of_below_103
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 103 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_bounded equal
  intro r hr _ a b s
  rcases lt_or_ge r 103 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_103 h s

end AllColours
