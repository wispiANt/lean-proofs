module

public import LowerRanks
public import UpperRanks

@[expose] public section

namespace TwoColours

theorem balanced_from_four {r : ℕ} (hr : 4 ≤ r) : Balanced r := by
  apply of_weighted (by omega)
  rcases le_or_gt r 29 with h | h
  · exact weighted_low hr h
  exact weighted_from_30 (by omega)

end TwoColours
