module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_63_50 : slice 63 50 = true := by decide +kernel
theorem test_63_49 : slice 63 49 = true := by decide +kernel
theorem test_63_48 : slice 63 48 = true := by decide +kernel
end RainbowP5.Sweep
