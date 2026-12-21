module

public import TreeSwitchZero.SieveSlice

@[expose] public section


/-! Order 22 with a largest branch of order six. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem test6_5 : bandTest 6 0 5 4 = true := by decide +kernel
theorem test6_6 : bandTest 6 6 6 4 = true := by decide +kernel
end TreeSwitchZero.Enumeration
