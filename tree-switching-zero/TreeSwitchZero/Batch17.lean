module

public import TreeSwitchZero.GoldenJoin

@[expose] public section


/-! Generated with batch_join.py 17. Each batch fixes
the order of the largest child. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def data17 : List (List (List ℤ)) := [
  [[-2], [-1], [1], [2], [0], [0], [0], [-1, -1], [-2, 0], [-1, 1], [3, 0, -6, 0]],
  [[-2], [0], [2], [-1], [-1], [1], [1], [-1, -1], [-2, 0], [-1, 1], [1, 0, -5, 0]],
  [[-2], [-1], [1], [2], [0], [0], [0], [-1, -1], [-2, 0], [-1, 1], [6, 0, -6, 0]],
  [[-2], [-1], [1], [2], [0], [0], [0], [-1, -1], [-2, 0], [-1, 1], [7, 0, -6, 0]]]

theorem valid17 : Valid 17 data17 := valid_of_check (by decide +kernel)

theorem group17_1 : golden 17 1 10 data17 = true := by decide +kernel

theorem group17_2 : golden 17 2 10 data17 = true := by decide +kernel

theorem group17_3 : golden 17 3 10 data17 = true := by decide +kernel

theorem group17_4 : golden 17 4 10 data17 = true := by decide +kernel

theorem group17_5 : golden 17 5 10 data17 = true := by decide +kernel

theorem group17_6 : golden 17 6 10 data17 = true := by decide +kernel

theorem group17_7 : golden 17 7 10 data17 = true := by decide +kernel

theorem group17_8 : golden 17 8 10 data17 = true := by decide +kernel

theorem order17 : GoldenCheck 17 := by
  apply by_golden (by decide) valid17 10
  intro m h
  rw [List.mem_range] at h
  interval_cases m
  · exact group17_1
  · exact group17_2
  · exact group17_3
  · exact group17_4
  · exact group17_5
  · exact group17_6
  · exact group17_7
  · exact group17_8

end TreeSwitchZero.Enumeration
