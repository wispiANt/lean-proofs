module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_56_45 : slice 56 45 = true := by decide +kernel
theorem test_56_44 : slice 56 44 = true := by decide +kernel
theorem test_56_43 : slice 56 43 = true := by decide +kernel
theorem test_56_42 : slice 56 42 = true := by decide +kernel
end RainbowP5.Sweep
