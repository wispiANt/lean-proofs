module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_47_46 : slice 47 46 = true := by decide +kernel
theorem test_47_45 : slice 47 45 = true := by decide +kernel
theorem test_47_44 : slice 47 44 = true := by decide +kernel
theorem test_47_43 : slice 47 43 = true := by decide +kernel
end RainbowP5.Sweep
