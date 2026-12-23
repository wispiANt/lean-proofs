module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_49_47 : slice 49 47 = true := by decide +kernel
theorem test_49_46 : slice 49 46 = true := by decide +kernel
theorem test_49_45 : slice 49 45 = true := by decide +kernel
theorem test_49_44 : slice 49 44 = true := by decide +kernel
end RainbowP5.Sweep
