module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_61_55 : slice 61 55 = true := by decide +kernel
theorem test_61_54 : slice 61 54 = true := by decide +kernel
end RainbowP5.Sweep
