module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_45_40 : slice 45 40 = true := by decide +kernel
theorem test_45_39 : slice 45 39 = true := by decide +kernel
theorem test_45_38 : slice 45 38 = true := by decide +kernel
theorem test_45_37 : slice 45 37 = true := by decide +kernel
theorem test_45_36 : slice 45 36 = true := by decide +kernel
end RainbowP5.Sweep
