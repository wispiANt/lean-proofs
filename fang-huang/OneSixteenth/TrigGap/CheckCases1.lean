module
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Cases of `sign_off2` by first band count. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_0 : bandAt 0 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_1 : bandAt 0 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_2 : bandAt 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_3 : bandAt 0 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_4 : bandAt 0 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_5 : bandAt 0 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_6 : bandAt 0 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_7 : bandAt 0 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_8 : bandAt 0 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_9 : bandAt 0 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_10 : bandAt 0 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_11 : bandAt 0 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_12 : bandAt 0 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_13 : bandAt 0 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_14 : bandAt 0 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_0_15 : bandAt 0 15 = true := by decide +kernel

theorem casesAt_0 : casesAt 0 = true := by
  change (List.range 16).all (bandAt 0) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 16 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_0_0, bandAt_0_1, bandAt_0_2, bandAt_0_3, bandAt_0_4, bandAt_0_5, bandAt_0_6, bandAt_0_7, bandAt_0_8, bandAt_0_9, bandAt_0_10, bandAt_0_11, bandAt_0_12, bandAt_0_13, bandAt_0_14, bandAt_0_15]

end TG
end FangHuang
