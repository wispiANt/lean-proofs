module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_45_44 : slice 45 44 = true := by decide +kernel
theorem test_45_43 : slice 45 43 = true := by decide +kernel
theorem test_45_42 : slice 45 42 = true := by decide +kernel
theorem test_45_41 : slice 45 41 = true := by decide +kernel
end RainbowP5.Sweep
