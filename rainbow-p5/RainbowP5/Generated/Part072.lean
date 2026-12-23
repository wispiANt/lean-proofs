module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_56_56 : slice 56 56 = true := by decide +kernel
theorem test_56_55 : slice 56 55 = true := by decide +kernel
end RainbowP5.Sweep
