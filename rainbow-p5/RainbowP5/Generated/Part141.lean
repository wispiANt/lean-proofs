module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_45_35 : slice 45 35 = true := by decide +kernel
theorem test_45_34 : slice 45 34 = true := by decide +kernel
theorem test_45_33 : slice 45 33 = true := by decide +kernel
theorem test_45_32 : slice 45 32 = true := by decide +kernel
theorem test_45_31 : slice 45 31 = true := by decide +kernel
theorem test_45_30 : slice 45 30 = true := by decide +kernel
theorem test_45_29 : slice 45 29 = true := by decide +kernel
theorem test_45_28 : slice 45 28 = true := by decide +kernel
end RainbowP5.Sweep
