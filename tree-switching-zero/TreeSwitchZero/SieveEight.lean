module

public import TreeSwitchZero.SieveSlice

@[expose] public section


/-! Order 22 with a largest branch of order eight. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem test8_6 : bandTest 8 0 6 6 = true := by decide +kernel
theorem test8_7 : bandTest 8 7 7 6 = true := by decide +kernel
theorem test8_8 : bandTest 8 8 8 6 = true := by decide +kernel
end TreeSwitchZero.Enumeration
