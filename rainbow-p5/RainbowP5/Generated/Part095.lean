module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_53_52 : slice 53 52 = true := by decide +kernel
theorem test_53_51 : slice 53 51 = true := by decide +kernel
theorem test_53_50 : slice 53 50 = true := by decide +kernel
end RainbowP5.Sweep
