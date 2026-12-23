module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_62_58 : slice 62 58 = true := by decide +kernel
theorem test_62_57 : slice 62 57 = true := by decide +kernel
end RainbowP5.Sweep
