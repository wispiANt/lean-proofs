module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_62_54 : slice 62 54 = true := by decide +kernel
theorem test_62_53 : slice 62 53 = true := by decide +kernel
theorem test_62_52 : slice 62 52 = true := by decide +kernel
end RainbowP5.Sweep
