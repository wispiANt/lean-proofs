module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_50_37 : slice 50 37 = true := by decide +kernel
theorem test_50_36 : slice 50 36 = true := by decide +kernel
theorem test_50_35 : slice 50 35 = true := by decide +kernel
theorem test_50_34 : slice 50 34 = true := by decide +kernel
theorem test_50_33 : slice 50 33 = true := by decide +kernel
theorem test_50_32 : slice 50 32 = true := by decide +kernel
theorem test_50_31 : slice 50 31 = true := by decide +kernel
end RainbowP5.Sweep
