module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_46_43 : slice 46 43 = true := by decide +kernel
theorem test_46_42 : slice 46 42 = true := by decide +kernel
theorem test_46_41 : slice 46 41 = true := by decide +kernel
theorem test_46_40 : slice 46 40 = true := by decide +kernel
end RainbowP5.Sweep
