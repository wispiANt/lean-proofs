module

public import TreeSwitchZero.SieveSlice

@[expose] public section


/-! Order 22 with a largest branch of order ten. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem test10_10 : bandTest 10 0 10 9 = true := by decide +kernel
end TreeSwitchZero.Enumeration
