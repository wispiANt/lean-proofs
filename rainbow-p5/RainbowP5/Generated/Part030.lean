module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_61_43 : slice 61 43 = true := by decide +kernel
theorem test_61_42 : slice 61 42 = true := by decide +kernel
theorem test_61_41 : slice 61 41 = true := by decide +kernel
theorem test_61_40 : slice 61 40 = true := by decide +kernel
end RainbowP5.Sweep
