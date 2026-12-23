module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_63_57 : slice 63 57 = true := by decide +kernel
theorem test_63_56 : slice 63 56 = true := by decide +kernel
end RainbowP5.Sweep
