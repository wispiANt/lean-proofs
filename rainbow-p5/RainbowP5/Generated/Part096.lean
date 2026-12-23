module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_53_49 : slice 53 49 = true := by decide +kernel
theorem test_53_48 : slice 53 48 = true := by decide +kernel
theorem test_53_47 : slice 53 47 = true := by decide +kernel
end RainbowP5.Sweep
