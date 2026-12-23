module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_63_39 : slice 63 39 = true := by decide +kernel
theorem test_63_38 : slice 63 38 = true := by decide +kernel
theorem test_63_37 : slice 63 37 = true := by decide +kernel
theorem test_63_36 : slice 63 36 = true := by decide +kernel
theorem test_63_35 : slice 63 35 = true := by decide +kernel
theorem test_63_34 : slice 63 34 = true := by decide +kernel
end RainbowP5.Sweep
