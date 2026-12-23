module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_51_43 : slice 51 43 = true := by decide +kernel
theorem test_51_42 : slice 51 42 = true := by decide +kernel
theorem test_51_41 : slice 51 41 = true := by decide +kernel
theorem test_51_40 : slice 51 40 = true := by decide +kernel
end RainbowP5.Sweep
