module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_63_53 : slice 63 53 = true := by decide +kernel
theorem test_63_52 : slice 63 52 = true := by decide +kernel
theorem test_63_51 : slice 63 51 = true := by decide +kernel
end RainbowP5.Sweep
