module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_61_47 : slice 61 47 = true := by decide +kernel
theorem test_61_46 : slice 61 46 = true := by decide +kernel
theorem test_61_45 : slice 61 45 = true := by decide +kernel
theorem test_61_44 : slice 61 44 = true := by decide +kernel
end RainbowP5.Sweep
