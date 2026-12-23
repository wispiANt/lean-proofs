module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_50_46 : slice 50 46 = true := by decide +kernel
theorem test_50_45 : slice 50 45 = true := by decide +kernel
theorem test_50_44 : slice 50 44 = true := by decide +kernel
theorem test_50_43 : slice 50 43 = true := by decide +kernel
end RainbowP5.Sweep
