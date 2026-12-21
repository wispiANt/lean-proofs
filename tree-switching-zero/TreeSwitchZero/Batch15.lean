module

public import TreeSwitchZero.BatchJoin

@[expose] public section


/-! Generated with batch_join.py 15. Each batch fixes
the order of the largest child. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def data15 : List (List (List ℤ)) := [
  [[-2], [-1], [1], [2], [0], [0], [0], [-1, -1], [-1, 1], [3, 0, -6, 0]],
  [[-2], [-1], [1], [2], [0], [0], [0], [-1, -1], [-1, 1], [7, 0, -6, 0]]]

theorem valid15 : Valid 15 data15 := valid_of_check (by decide +kernel)

theorem group15_1 : group 15 1 data15 = true := by decide +kernel

theorem group15_2 : group 15 2 data15 = true := by decide +kernel

theorem group15_3 : group 15 3 data15 = true := by decide +kernel

theorem group15_4 : group 15 4 data15 = true := by decide +kernel

theorem group15_5 : group 15 5 data15 = true := by decide +kernel

theorem group15_6 : group 15 6 data15 = true := by decide +kernel

theorem group15_7 : group 15 7 data15 = true := by decide +kernel

theorem order15 : OrderCheck 15 := by
  apply by_groups (by decide) valid15
  intro m h
  rw [List.mem_range] at h
  interval_cases m
  · exact group15_1
  · exact group15_2
  · exact group15_3
  · exact group15_4
  · exact group15_5
  · exact group15_6
  · exact group15_7

end TreeSwitchZero.Enumeration
