module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_59_43 : slice 59 43 = true := by decide +kernel
theorem test_59_42 : slice 59 42 = true := by decide +kernel
theorem test_59_41 : slice 59 41 = true := by decide +kernel
theorem test_59_40 : slice 59 40 = true := by decide +kernel
end RainbowP5.Sweep
