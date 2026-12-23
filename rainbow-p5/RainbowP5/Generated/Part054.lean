module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_58_58 : slice 58 58 = true := by decide +kernel
theorem test_58_57 : slice 58 57 = true := by decide +kernel
end RainbowP5.Sweep
