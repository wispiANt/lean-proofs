module

public import TreeSwitchZero.SieveSlice

@[expose] public section


/-! Order 22 with a largest branch of order seven. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem band_seven_top : bandTest 7 7 7 5 = true := by decide +kernel

end TreeSwitchZero.Enumeration
