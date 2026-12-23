module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_63_55 : slice 63 55 = true := by decide +kernel
theorem test_63_54 : slice 63 54 = true := by decide +kernel
end RainbowP5.Sweep
