module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_54_50 : slice 54 50 = true := by decide +kernel
theorem test_54_49 : slice 54 49 = true := by decide +kernel
theorem test_54_48 : slice 54 48 = true := by decide +kernel
end RainbowP5.Sweep
