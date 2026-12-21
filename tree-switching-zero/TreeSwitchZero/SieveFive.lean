module

public import TreeSwitchZero.SieveSlice

@[expose] public section


/-! Order 22 with a largest branch of order five. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem test5_5 : bandTest 5 0 5 3 = true := by decide +kernel
end TreeSwitchZero.Enumeration
