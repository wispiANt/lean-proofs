module
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Cases of `sign_off2` by first band count. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_0 : bandAt 2 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_1 : bandAt 2 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_2 : bandAt 2 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_3 : bandAt 2 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_4 : bandAt 2 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_5 : bandAt 2 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_6 : bandAt 2 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_7 : bandAt 2 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_8 : bandAt 2 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_9 : bandAt 2 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_10 : bandAt 2 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_11 : bandAt 2 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_12 : bandAt 2 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_2_13 : bandAt 2 13 = true := by decide +kernel

theorem casesAt_2 : casesAt 2 = true := by
  change (List.range 14).all (bandAt 2) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 14 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_2_0, bandAt_2_1, bandAt_2_2, bandAt_2_3, bandAt_2_4, bandAt_2_5, bandAt_2_6, bandAt_2_7, bandAt_2_8, bandAt_2_9, bandAt_2_10, bandAt_2_11, bandAt_2_12, bandAt_2_13]

end TG
end FangHuang
