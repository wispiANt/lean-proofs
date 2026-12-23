module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_48_43 : slice 48 43 = true := by decide +kernel
theorem test_48_42 : slice 48 42 = true := by decide +kernel
theorem test_48_41 : slice 48 41 = true := by decide +kernel
theorem test_48_40 : slice 48 40 = true := by decide +kernel
end RainbowP5.Sweep
