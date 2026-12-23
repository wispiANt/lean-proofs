module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_58_45 : slice 58 45 = true := by decide +kernel
theorem test_58_44 : slice 58 44 = true := by decide +kernel
theorem test_58_43 : slice 58 43 = true := by decide +kernel
theorem test_58_42 : slice 58 42 = true := by decide +kernel
end RainbowP5.Sweep
