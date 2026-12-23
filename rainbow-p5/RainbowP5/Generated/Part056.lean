module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_58_54 : slice 58 54 = true := by decide +kernel
theorem test_58_53 : slice 58 53 = true := by decide +kernel
theorem test_58_52 : slice 58 52 = true := by decide +kernel
end RainbowP5.Sweep
