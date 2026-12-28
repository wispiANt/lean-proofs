module

public import Saving
public import Mathlib.Tactic.IntervalCases
public import MidRank51
public import MidRank52
public import MidRank53
public import MidRank54
public import MidRank55
public import MidRank56
public import MidRank57
public import MidRank58
public import MidRank59
public import MidRank60
public import MidRank61
public import MidRank62
public import MidRank63
public import MidRank64
public import MidRank65
public import MidRank66
public import MidRank67
public import MidRank68
public import MidRank69
public import MidRank70
public import MidRank71
public import MidRank72
public import MidRank73
public import MidRank74
public import MidRank75
public import MidRank76
public import MidRank77
public import MidRank78
public import MidRank79
public import MidRank80
public import MidRank81
public import MidRank82
public import MidRank83
public import MidRank84
public import MidRank85
public import MidRank86
public import MidRank87
public import MidRank88
public import MidRank89
public import MidRank90
public import MidRank91
public import MidRank92
public import MidRank93

@[expose] public section

namespace TwoColours

/-- One weighted certificate per rank. -/
theorem mid_weighted {r : ℕ} (hl : 51 ≤ r) (hu : r ≤ 93) : Weighted r := by
  interval_cases r
  · exact Cells.MidRank51.weighted
  · exact Cells.MidRank52.weighted
  · exact Cells.MidRank53.weighted
  · exact Cells.MidRank54.weighted
  · exact Cells.MidRank55.weighted
  · exact Cells.MidRank56.weighted
  · exact Cells.MidRank57.weighted
  · exact Cells.MidRank58.weighted
  · exact Cells.MidRank59.weighted
  · exact Cells.MidRank60.weighted
  · exact Cells.MidRank61.weighted
  · exact Cells.MidRank62.weighted
  · exact Cells.MidRank63.weighted
  · exact Cells.MidRank64.weighted
  · exact Cells.MidRank65.weighted
  · exact Cells.MidRank66.weighted
  · exact Cells.MidRank67.weighted
  · exact Cells.MidRank68.weighted
  · exact Cells.MidRank69.weighted
  · exact Cells.MidRank70.weighted
  · exact Cells.MidRank71.weighted
  · exact Cells.MidRank72.weighted
  · exact Cells.MidRank73.weighted
  · exact Cells.MidRank74.weighted
  · exact Cells.MidRank75.weighted
  · exact Cells.MidRank76.weighted
  · exact Cells.MidRank77.weighted
  · exact Cells.MidRank78.weighted
  · exact Cells.MidRank79.weighted
  · exact Cells.MidRank80.weighted
  · exact Cells.MidRank81.weighted
  · exact Cells.MidRank82.weighted
  · exact Cells.MidRank83.weighted
  · exact Cells.MidRank84.weighted
  · exact Cells.MidRank85.weighted
  · exact Cells.MidRank86.weighted
  · exact Cells.MidRank87.weighted
  · exact Cells.MidRank88.weighted
  · exact Cells.MidRank89.weighted
  · exact Cells.MidRank90.weighted
  · exact Cells.MidRank91.weighted
  · exact Cells.MidRank92.weighted
  · exact Cells.MidRank93.weighted

end TwoColours
