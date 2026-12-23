module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_54_43 : slice 54 43 = true := by decide +kernel
theorem test_54_42 : slice 54 42 = true := by decide +kernel
theorem test_54_41 : slice 54 41 = true := by decide +kernel
theorem test_54_40 : slice 54 40 = true := by decide +kernel
end RainbowP5.Sweep
