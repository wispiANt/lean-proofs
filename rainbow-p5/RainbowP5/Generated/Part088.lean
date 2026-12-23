module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_54_53 : slice 54 53 = true := by decide +kernel
theorem test_54_52 : slice 54 52 = true := by decide +kernel
theorem test_54_51 : slice 54 51 = true := by decide +kernel
end RainbowP5.Sweep
