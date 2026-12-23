module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_62_51 : slice 62 51 = true := by decide +kernel
theorem test_62_50 : slice 62 50 = true := by decide +kernel
theorem test_62_49 : slice 62 49 = true := by decide +kernel
end RainbowP5.Sweep
