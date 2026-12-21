module

public import TreeSwitchZero.GoldenJoin
public import TreeSwitchZero.TwentyData

@[expose] public section


/-! Order twenty, divided by the size of the largest branch. -/
namespace TreeSwitchZero.Enumeration
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem twenty_1 : golden 20 1 9 data20 = true := by decide +kernel


theorem twenty_2 : golden 20 2 9 data20 = true := by decide +kernel


theorem twenty_3 : golden 20 3 9 data20 = true := by decide +kernel


theorem twenty_4 : golden 20 4 9 data20 = true := by decide +kernel


theorem twenty_5 : golden 20 5 9 data20 = true := by decide +kernel

end TreeSwitchZero.Enumeration
