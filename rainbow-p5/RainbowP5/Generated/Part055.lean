module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_58_56 : slice 58 56 = true := by decide +kernel
theorem test_58_55 : slice 58 55 = true := by decide +kernel
end RainbowP5.Sweep
