module

public import TreeSwitchZero.SieveSlice

@[expose] public section


/-! Order 22 with a largest branch of order nine. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem test9_7 : bandTest 9 0 7 8 = true := by decide +kernel
theorem test9_9 : bandTest 9 8 9 8 = true := by decide +kernel
end TreeSwitchZero.Enumeration
