module
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Cases of `sign_off2` by first band count. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_10_0 : bandAt 10 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_10_1 : bandAt 10 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_10_2 : bandAt 10 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_10_3 : bandAt 10 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_10_4 : bandAt 10 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_10_5 : bandAt 10 5 = true := by decide +kernel

theorem casesAt_10 : casesAt 10 = true := by
  change (List.range 6).all (bandAt 10) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 6 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_10_0, bandAt_10_1, bandAt_10_2, bandAt_10_3, bandAt_10_4, bandAt_10_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_11_0 : bandAt 11 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_11_1 : bandAt 11 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_11_2 : bandAt 11 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_11_3 : bandAt 11 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_11_4 : bandAt 11 4 = true := by decide +kernel

theorem casesAt_11 : casesAt 11 = true := by
  change (List.range 5).all (bandAt 11) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 5 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_11_0, bandAt_11_1, bandAt_11_2, bandAt_11_3, bandAt_11_4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_12_0 : bandAt 12 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_12_1 : bandAt 12 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_12_2 : bandAt 12 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_12_3 : bandAt 12 3 = true := by decide +kernel

theorem casesAt_12 : casesAt 12 = true := by
  change (List.range 4).all (bandAt 12) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 4 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_12_0, bandAt_12_1, bandAt_12_2, bandAt_12_3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_13_0 : bandAt 13 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_13_1 : bandAt 13 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_13_2 : bandAt 13 2 = true := by decide +kernel

theorem casesAt_13 : casesAt 13 = true := by
  change (List.range 3).all (bandAt 13) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 3 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_13_0, bandAt_13_1, bandAt_13_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_14_0 : bandAt 14 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_14_1 : bandAt 14 1 = true := by decide +kernel

theorem casesAt_14 : casesAt 14 = true := by
  change (List.range 2).all (bandAt 14) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 2 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_14_0, bandAt_14_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_15_0 : bandAt 15 0 = true := by decide +kernel

theorem casesAt_15 : casesAt 15 = true := by
  change (List.range 1).all (bandAt 15) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 1 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_15_0]

end TG
end FangHuang
