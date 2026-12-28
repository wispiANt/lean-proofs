module

public import Range240
public import Range290
public import Range350
public import Range420
public import Range520
public import Range640
public import Range800

@[expose] public section

namespace AllColours

theorem unequal_from_240 {r : ℕ} (hr : 240 ≤ r) {a b : ℝ} (s : Large.Split a b) :
    UnequalScalar r a b := by
  by_cases h240 : r < 290
  · exact Bounded.range240 (by omega) (by omega) s
  by_cases h290 : r < 350
  · exact Bounded.range290 (by omega) (by omega) s
  by_cases h350 : r < 420
  · exact Bounded.range350 (by omega) (by omega) s
  by_cases h420 : r < 520
  · exact Bounded.range420 (by omega) (by omega) s
  by_cases h520 : r < 640
  · exact Bounded.range520 (by omega) (by omega) s
  by_cases h640 : r < 800
  · exact Bounded.range640 (by omega) (by omega) s
  by_cases h800 : r < 1024
  · exact Bounded.range800 (by omega) (by omega) s
  exact unequal_from_1024 (by omega) s

theorem of_below_240
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (bounded : ∀ r : ℕ, 4 ≤ r → r < 240 → ∀ a b : ℝ, Large.Split a b → UnequalScalar r a b) :
    Statement := by
  apply of_bounded equal
  intro r hr _ a b s
  rcases lt_or_ge r 240 with h|h
  · exact bounded r hr h a b s
  · exact unequal_from_240 h s

end AllColours
