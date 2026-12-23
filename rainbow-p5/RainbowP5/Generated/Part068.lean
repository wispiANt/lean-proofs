module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_57_43 : slice 57 43 = true := by decide +kernel
theorem test_57_42 : slice 57 42 = true := by decide +kernel
theorem test_57_41 : slice 57 41 = true := by decide +kernel
theorem test_57_40 : slice 57 40 = true := by decide +kernel
end RainbowP5.Sweep
