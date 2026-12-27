module

public import SixTable
public import Mathlib.Tactic.IntervalCases
public import ExactLow4
public import ExactLow5
public import ExactLow7
public import ExactLow8
public import ExactLow9
public import ExactLow10
public import ExactLow11
public import ExactLow12
public import ExactLow13
public import ExactLow14
public import ExactLow15
public import ExactLow16
public import ExactLow17
public import ExactLow18
public import ExactLow19
public import ExactLow20
public import ExactLow21
public import ExactLow22
public import ExactLow23
public import ExactLow24
public import ExactLow25
public import ExactLow26
public import ExactLow27
public import ExactLow28
public import ExactLow29

@[expose] public section

namespace TwoColours

theorem weighted_low {r : ℕ} (hr : 4 ≤ r) (hu : r ≤ 29) : Weighted r := by
  interval_cases r
  · exact Cells.ExactLow4.weighted le_rfl le_rfl
  · exact Cells.ExactLow5.weighted le_rfl le_rfl
  · exact Six.weighted
  · exact Cells.ExactLow7.weighted
  · exact Cells.ExactLow8.weighted
  · exact Cells.ExactLow9.weighted
  · exact Cells.ExactLow10.weighted
  · exact Cells.ExactLow11.weighted
  · exact Cells.ExactLow12.weighted
  · exact Cells.ExactLow13.weighted
  · exact Cells.ExactLow14.weighted
  · exact Cells.ExactLow15.weighted
  · exact Cells.ExactLow16.weighted
  · exact Cells.ExactLow17.weighted
  · exact Cells.ExactLow18.weighted
  · exact Cells.ExactLow19.weighted
  · exact Cells.ExactLow20.weighted
  · exact Cells.ExactLow21.weighted
  · exact Cells.ExactLow22.weighted
  · exact Cells.ExactLow23.weighted
  · exact Cells.ExactLow24.weighted
  · exact Cells.ExactLow25.weighted
  · exact Cells.ExactLow26.weighted
  · exact Cells.ExactLow27.weighted
  · exact Cells.ExactLow28.weighted
  · exact Cells.ExactLow29.weighted

end TwoColours
