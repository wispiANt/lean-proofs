module

public import Saving
public import Mathlib.Tactic.IntervalCases
public import MidRank30
public import MidRank31
public import MidRank32
public import MidRank33
public import MidRank34
public import MidRank35
public import MidRank36
public import MidRank37
public import MidRank38
public import MidRank39
public import MidRank40
public import MidRank41
public import MidRank42
public import MidRank43
public import MidRank44
public import MidRank45
public import MidRank46
public import MidRank47
public import MidRank48
public import MidRank49

@[expose] public section

namespace TwoColours

/-- One weighted certificate per rank. -/
theorem mid_below_weighted {r : ℕ} (hl : 30 ≤ r) (hu : r ≤ 49) : Weighted r := by
  interval_cases r
  · exact Cells.MidRank30.weighted
  · exact Cells.MidRank31.weighted
  · exact Cells.MidRank32.weighted
  · exact Cells.MidRank33.weighted
  · exact Cells.MidRank34.weighted
  · exact Cells.MidRank35.weighted
  · exact Cells.MidRank36.weighted
  · exact Cells.MidRank37.weighted
  · exact Cells.MidRank38.weighted
  · exact Cells.MidRank39.weighted
  · exact Cells.MidRank40.weighted
  · exact Cells.MidRank41.weighted
  · exact Cells.MidRank42.weighted
  · exact Cells.MidRank43.weighted
  · exact Cells.MidRank44.weighted
  · exact Cells.MidRank45.weighted
  · exact Cells.MidRank46.weighted
  · exact Cells.MidRank47.weighted
  · exact Cells.MidRank48.weighted
  · exact Cells.MidRank49.weighted

end TwoColours
