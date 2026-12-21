module

public import TreeSwitchZero.GoldenJoin
public import TreeSwitchZero.TwentyData

@[expose] public section


/-! Order twenty, divided by the size of the largest branch. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem twenty_10 : golden 20 10 9 data20 = true := by decide +kernel

end TreeSwitchZero.Enumeration
