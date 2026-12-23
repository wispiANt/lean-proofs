module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_58_51 : slice 58 51 = true := by decide +kernel
theorem test_58_50 : slice 58 50 = true := by decide +kernel
theorem test_58_49 : slice 58 49 = true := by decide +kernel
end RainbowP5.Sweep
