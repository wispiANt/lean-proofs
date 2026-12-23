module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_53_46 : slice 53 46 = true := by decide +kernel
theorem test_53_45 : slice 53 45 = true := by decide +kernel
theorem test_53_44 : slice 53 44 = true := by decide +kernel
theorem test_53_43 : slice 53 43 = true := by decide +kernel
end RainbowP5.Sweep
