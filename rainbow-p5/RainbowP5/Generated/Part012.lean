module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_62_62 : slice 62 62 = true := by decide +kernel
theorem test_62_61 : slice 62 61 = true := by decide +kernel
end RainbowP5.Sweep
