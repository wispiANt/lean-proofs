module

public import Large
public import MidRange
public import MidBelow
public import ExactLow50

@[expose] public section

namespace TwoColours

theorem weighted_from_30 {r : ℕ} (hr : 30 ≤ r) : Weighted r := by
  rcases lt_trichotomy r 50 with h|h|h
  · exact mid_below_weighted hr (by omega)
  · subst r
    exact Cells.ExactLow50.weighted
  rcases lt_or_ge r 94 with h'|h'
  · exact mid_weighted (by omega) (by omega)
  exact weighted_upper h'

end TwoColours
