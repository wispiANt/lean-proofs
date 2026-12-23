module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_57_47 : slice 57 47 = true := by decide +kernel
theorem test_57_46 : slice 57 46 = true := by decide +kernel
theorem test_57_45 : slice 57 45 = true := by decide +kernel
theorem test_57_44 : slice 57 44 = true := by decide +kernel
end RainbowP5.Sweep
