module
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Cases of `sign_off2` by first band count. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_0 : bandAt 1 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_1 : bandAt 1 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_2 : bandAt 1 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_3 : bandAt 1 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_4 : bandAt 1 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_5 : bandAt 1 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_6 : bandAt 1 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_7 : bandAt 1 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_8 : bandAt 1 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_9 : bandAt 1 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_10 : bandAt 1 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_11 : bandAt 1 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_12 : bandAt 1 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_13 : bandAt 1 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_1_14 : bandAt 1 14 = true := by decide +kernel

theorem casesAt_1 : casesAt 1 = true := by
  change (List.range 15).all (bandAt 1) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 15 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_1_0, bandAt_1_1, bandAt_1_2, bandAt_1_3, bandAt_1_4, bandAt_1_5, bandAt_1_6, bandAt_1_7, bandAt_1_8, bandAt_1_9, bandAt_1_10, bandAt_1_11, bandAt_1_12, bandAt_1_13, bandAt_1_14]

end TG
end FangHuang
