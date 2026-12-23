module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_59_53 : slice 59 53 = true := by decide +kernel
theorem test_59_52 : slice 59 52 = true := by decide +kernel
theorem test_59_51 : slice 59 51 = true := by decide +kernel
end RainbowP5.Sweep
