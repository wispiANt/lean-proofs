module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_53_42 : slice 53 42 = true := by decide +kernel
theorem test_53_41 : slice 53 41 = true := by decide +kernel
theorem test_53_40 : slice 53 40 = true := by decide +kernel
theorem test_53_39 : slice 53 39 = true := by decide +kernel
theorem test_53_38 : slice 53 38 = true := by decide +kernel
end RainbowP5.Sweep
