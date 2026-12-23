module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_51_47 : slice 51 47 = true := by decide +kernel
theorem test_51_46 : slice 51 46 = true := by decide +kernel
theorem test_51_45 : slice 51 45 = true := by decide +kernel
theorem test_51_44 : slice 51 44 = true := by decide +kernel
end RainbowP5.Sweep
