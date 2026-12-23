module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_51_50 : slice 51 50 = true := by decide +kernel
theorem test_51_49 : slice 51 49 = true := by decide +kernel
theorem test_51_48 : slice 51 48 = true := by decide +kernel
end RainbowP5.Sweep
