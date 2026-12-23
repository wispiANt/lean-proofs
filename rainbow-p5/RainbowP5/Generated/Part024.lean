module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_61_59 : slice 61 59 = true := by decide +kernel
theorem test_61_58 : slice 61 58 = true := by decide +kernel
end RainbowP5.Sweep
