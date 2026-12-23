module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_54_47 : slice 54 47 = true := by decide +kernel
theorem test_54_46 : slice 54 46 = true := by decide +kernel
theorem test_54_45 : slice 54 45 = true := by decide +kernel
theorem test_54_44 : slice 54 44 = true := by decide +kernel
end RainbowP5.Sweep
