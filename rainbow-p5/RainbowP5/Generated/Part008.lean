module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_63_43 : slice 63 43 = true := by decide +kernel
theorem test_63_42 : slice 63 42 = true := by decide +kernel
theorem test_63_41 : slice 63 41 = true := by decide +kernel
theorem test_63_40 : slice 63 40 = true := by decide +kernel
end RainbowP5.Sweep
