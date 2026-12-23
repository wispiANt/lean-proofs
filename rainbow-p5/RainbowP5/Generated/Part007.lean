module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_63_47 : slice 63 47 = true := by decide +kernel
theorem test_63_46 : slice 63 46 = true := by decide +kernel
theorem test_63_45 : slice 63 45 = true := by decide +kernel
theorem test_63_44 : slice 63 44 = true := by decide +kernel
end RainbowP5.Sweep
