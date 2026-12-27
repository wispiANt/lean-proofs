module
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Cases of `sign_off2` by first band count. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_0 : bandAt 5 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_1 : bandAt 5 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_2 : bandAt 5 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_3 : bandAt 5 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_4 : bandAt 5 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_5 : bandAt 5 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_6 : bandAt 5 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_7 : bandAt 5 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_8 : bandAt 5 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_9 : bandAt 5 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_5_10 : bandAt 5 10 = true := by decide +kernel

theorem casesAt_5 : casesAt 5 = true := by
  change (List.range 11).all (bandAt 5) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 11 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_5_0, bandAt_5_1, bandAt_5_2, bandAt_5_3, bandAt_5_4, bandAt_5_5, bandAt_5_6, bandAt_5_7, bandAt_5_8, bandAt_5_9, bandAt_5_10]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_0 : bandAt 6 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_1 : bandAt 6 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_2 : bandAt 6 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_3 : bandAt 6 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_4 : bandAt 6 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_5 : bandAt 6 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_6 : bandAt 6 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_7 : bandAt 6 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_8 : bandAt 6 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_6_9 : bandAt 6 9 = true := by decide +kernel

theorem casesAt_6 : casesAt 6 = true := by
  change (List.range 10).all (bandAt 6) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 10 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_6_0, bandAt_6_1, bandAt_6_2, bandAt_6_3, bandAt_6_4, bandAt_6_5, bandAt_6_6, bandAt_6_7, bandAt_6_8, bandAt_6_9]

end TG
end FangHuang
