module

public import TreeSwitchZero.TwentyGroup5
public import TreeSwitchZero.TwentyGroup6
public import TreeSwitchZero.TwentyGroup7
public import TreeSwitchZero.TwentyGroup8
public import TreeSwitchZero.TwentyGroup9
public import TreeSwitchZero.TwentyGroup10

@[expose] public section


/-! Gather all ten possible sizes of the largest branch at order twenty. -/
namespace TreeSwitchZero.Enumeration

theorem order20 : GoldenCheck 20 := by
  apply by_golden (by decide) valid20 9
  intro m h
  rw [List.mem_range] at h
  interval_cases m
  · exact twenty_1
  · exact twenty_2
  · exact twenty_3
  · exact twenty_4
  · exact twenty_5
  · exact twenty_6
  · exact twenty_7
  · exact twenty_8
  · exact twenty_9
  · exact twenty_10

end TreeSwitchZero.Enumeration
