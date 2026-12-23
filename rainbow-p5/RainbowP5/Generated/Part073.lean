module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_56_54 : slice 56 54 = true := by decide +kernel
theorem test_56_53 : slice 56 53 = true := by decide +kernel
theorem test_56_52 : slice 56 52 = true := by decide +kernel
end RainbowP5.Sweep
