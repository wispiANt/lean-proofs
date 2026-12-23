module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_42_36 : slice 42 36 = true := by decide +kernel
theorem test_42_35 : slice 42 35 = true := by decide +kernel
theorem test_42_34 : slice 42 34 = true := by decide +kernel
theorem test_42_33 : slice 42 33 = true := by decide +kernel
theorem test_42_32 : slice 42 32 = true := by decide +kernel
theorem test_42_31 : slice 42 31 = true := by decide +kernel
theorem test_42_30 : slice 42 30 = true := by decide +kernel
end RainbowP5.Sweep
