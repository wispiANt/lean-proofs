module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_62_45 : slice 62 45 = true := by decide +kernel
theorem test_62_44 : slice 62 44 = true := by decide +kernel
theorem test_62_43 : slice 62 43 = true := by decide +kernel
theorem test_62_42 : slice 62 42 = true := by decide +kernel
end RainbowP5.Sweep
