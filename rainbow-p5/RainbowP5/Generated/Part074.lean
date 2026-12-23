module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_56_51 : slice 56 51 = true := by decide +kernel
theorem test_56_50 : slice 56 50 = true := by decide +kernel
theorem test_56_49 : slice 56 49 = true := by decide +kernel
end RainbowP5.Sweep
