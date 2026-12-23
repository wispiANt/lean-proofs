module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_40_36 : slice 40 36 = true := by decide +kernel
theorem test_40_35 : slice 40 35 = true := by decide +kernel
theorem test_40_34 : slice 40 34 = true := by decide +kernel
theorem test_40_33 : slice 40 33 = true := by decide +kernel
theorem test_40_32 : slice 40 32 = true := by decide +kernel
theorem test_40_31 : slice 40 31 = true := by decide +kernel
theorem test_40_30 : slice 40 30 = true := by decide +kernel
end RainbowP5.Sweep
