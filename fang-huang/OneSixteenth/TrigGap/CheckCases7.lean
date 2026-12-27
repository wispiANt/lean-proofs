module
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Cases of `sign_off2` by first band count. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_0 : bandAt 7 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_1 : bandAt 7 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_2 : bandAt 7 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_3 : bandAt 7 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_4 : bandAt 7 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_5 : bandAt 7 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_6 : bandAt 7 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_7 : bandAt 7 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_7_8 : bandAt 7 8 = true := by decide +kernel

theorem casesAt_7 : casesAt 7 = true := by
  change (List.range 9).all (bandAt 7) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 9 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_7_0, bandAt_7_1, bandAt_7_2, bandAt_7_3, bandAt_7_4, bandAt_7_5, bandAt_7_6, bandAt_7_7, bandAt_7_8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_8_0 : bandAt 8 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_8_1 : bandAt 8 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_8_2 : bandAt 8 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_8_3 : bandAt 8 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_8_4 : bandAt 8 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_8_5 : bandAt 8 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_8_6 : bandAt 8 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_8_7 : bandAt 8 7 = true := by decide +kernel

theorem casesAt_8 : casesAt 8 = true := by
  change (List.range 8).all (bandAt 8) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 8 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_8_0, bandAt_8_1, bandAt_8_2, bandAt_8_3, bandAt_8_4, bandAt_8_5, bandAt_8_6, bandAt_8_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_9_0 : bandAt 9 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_9_1 : bandAt 9 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_9_2 : bandAt 9 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_9_3 : bandAt 9 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_9_4 : bandAt 9 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_9_5 : bandAt 9 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_9_6 : bandAt 9 6 = true := by decide +kernel

theorem casesAt_9 : casesAt 9 = true := by
  change (List.range 7).all (bandAt 9) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 7 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_9_0, bandAt_9_1, bandAt_9_2, bandAt_9_3, bandAt_9_4, bandAt_9_5, bandAt_9_6]

end TG
end FangHuang
