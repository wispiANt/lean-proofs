module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_63_63 : slice 63 63 = true := by decide +kernel
theorem test_63_62 : slice 63 62 = true := by decide +kernel
end RainbowP5.Sweep
