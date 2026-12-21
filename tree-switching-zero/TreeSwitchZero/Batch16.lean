module

public import TreeSwitchZero.BatchJoin

@[expose] public section


/-! Generated with batch_join.py 16. Each batch fixes
the order of the largest child. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def data16 : List (List (List ℤ)) := [
  [[-1], [1], [0], [0], [0], [0], [-1, -1], [-2, 0], [-1, 1], [12, 0, -9, 0]],
  [[-1], [1], [0], [0], [-1, -1], [-2, 0], [-1, 1], [-4, 0, 17, 0, -9, 0]],
  [[-1], [1], [0], [0], [-1, -1], [-2, 0], [-1, 1], [-3, 0, 17, 0, -9, 0]],
  [[-1], [1], [0], [0], [-1, -1], [-2, 0], [-1, 1], [-2, 0, 17, 0, -9, 0]],
  [[-1], [1], [0], [0], [0], [0], [-1, -1], [-6, 0], [-3, 0], [-2, 0], [-1, 1]],
  [[-1], [1], [0], [0], [-1, -1], [-2, 0], [-1, 1], [-10, 0, 21, 0, -9, 0]],
  [[-2], [-1], [1], [2], [0], [0], [0], [0], [0], [0], [-1, -1], [-7, 0], [-1, 1]],
  [[-2], [2], [-1], [-1], [1], [1], [0], [0], [0], [0], [-1, -1], [-6, 0], [-1, 1]],
  [[-2], [-1], [1], [2], [0], [0], [0], [0], [-1, -1], [-1, 1], [8, 0, -7, 0]],
  [[-1], [1], [0], [0], [-1, -1], [-2, 0], [-1, 1], [-8, 0, 21, 0, -9, 0]],
  [[-1], [1], [0], [0], [-1, -1], [-2, 0], [-1, 1], [-2, 0, 20, 0, -9, 0]],
  [[-1], [1], [0], [0], [-1, -1], [-5, 0], [-2, 0], [-1, 1], [2, 0, -4, 0]],
  [[-2], [-1], [1], [2], [0], [0], [0], [0], [-1, -1], [-1, 1], [4, 0, -7, 0]],
  [[-2], [2], [-1], [-1], [0], [0], [1], [1], [-1, -1], [-1, 1], [3, 0, -6, 0]],
  [[-1], [1], [0], [0], [-1, -1], [-2, 0], [-1, 1], [-6, 0, 21, 0, -9, 0]],
  [[-2], [-1], [1], [2], [0], [0], [-1, -1], [-1, 1], [-2, 0, 9, 0, -7, 0]],
  [[-2], [-1], [1], [2], [0], [0], [-1, -1], [-1, 1], [-1, 0, 9, 0, -7, 0]],
  [[-2], [-1], [1], [2], [0], [0], [-1, -1], [-1, 1], [-2, 0, 10, 0, -7, 0]],
  [[-2], [2], [0], [0], [-1], [-1], [-1], [1], [1], [1], [-1, -1], [-5, 0], [-1, 1]],
  [[-2], [-1], [1], [2], [0], [0], [-1, -1], [-1, 1], [-3, 0, 11, 0, -7, 0]]]

theorem valid16 : Valid 16 data16 := valid_of_check (by decide +kernel)

theorem group16_1 : group 16 1 data16 = true := by decide +kernel

theorem group16_2 : group 16 2 data16 = true := by decide +kernel

theorem group16_3 : group 16 3 data16 = true := by decide +kernel

theorem group16_4 : group 16 4 data16 = true := by decide +kernel

theorem group16_5 : group 16 5 data16 = true := by decide +kernel

theorem group16_6 : group 16 6 data16 = true := by decide +kernel

theorem group16_7 : group 16 7 data16 = true := by decide +kernel

theorem group16_8 : group 16 8 data16 = true := by decide +kernel

theorem order16 : OrderCheck 16 := by
  apply by_groups (by decide) valid16
  intro m h
  rw [List.mem_range] at h
  interval_cases m
  · exact group16_1
  · exact group16_2
  · exact group16_3
  · exact group16_4
  · exact group16_5
  · exact group16_6
  · exact group16_7
  · exact group16_8

end TreeSwitchZero.Enumeration
