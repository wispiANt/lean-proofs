module
public import OneSixteenth.TrigGap.SignOff2Defs

@[expose] public section

set_option Elab.async false


/-! Cases of `sign_off2` by first band count. Kernel checks only (`decide +kernel`). -/
namespace FangHuang
namespace TG

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_0 : bandAt 4 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_1 : bandAt 4 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_2 : bandAt 4 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_3 : bandAt 4 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_4 : bandAt 4 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_5 : bandAt 4 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_6 : bandAt 4 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_7 : bandAt 4 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_8 : bandAt 4 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_9 : bandAt 4 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_10 : bandAt 4 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bandAt_4_11 : bandAt 4 11 = true := by decide +kernel

theorem casesAt_4 : casesAt 4 = true := by
  change (List.range 12).all (bandAt 4) = true
  apply List.all_eq_true.mpr
  intro i hi
  have h : i < 12 := List.mem_range.mp hi
  interval_cases i
  exacts [bandAt_4_0, bandAt_4_1, bandAt_4_2, bandAt_4_3, bandAt_4_4, bandAt_4_5, bandAt_4_6, bandAt_4_7, bandAt_4_8, bandAt_4_9, bandAt_4_10, bandAt_4_11]

end TG
end FangHuang
