module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_43_43 : slice 43 43 = true := by decide +kernel
theorem test_43_42 : slice 43 42 = true := by decide +kernel
theorem test_43_41 : slice 43 41 = true := by decide +kernel
theorem test_43_40 : slice 43 40 = true := by decide +kernel
end RainbowP5.Sweep
