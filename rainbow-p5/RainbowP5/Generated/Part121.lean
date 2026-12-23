module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_49_43 : slice 49 43 = true := by decide +kernel
theorem test_49_42 : slice 49 42 = true := by decide +kernel
theorem test_49_41 : slice 49 41 = true := by decide +kernel
theorem test_49_40 : slice 49 40 = true := by decide +kernel
end RainbowP5.Sweep
