module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_50_42 : slice 50 42 = true := by decide +kernel
theorem test_50_41 : slice 50 41 = true := by decide +kernel
theorem test_50_40 : slice 50 40 = true := by decide +kernel
theorem test_50_39 : slice 50 39 = true := by decide +kernel
theorem test_50_38 : slice 50 38 = true := by decide +kernel
end RainbowP5.Sweep
