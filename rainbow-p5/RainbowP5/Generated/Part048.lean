module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_59_50 : slice 59 50 = true := by decide +kernel
theorem test_59_49 : slice 59 49 = true := by decide +kernel
theorem test_59_48 : slice 59 48 = true := by decide +kernel
end RainbowP5.Sweep
