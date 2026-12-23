module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_50_49 : slice 50 49 = true := by decide +kernel
theorem test_50_48 : slice 50 48 = true := by decide +kernel
theorem test_50_47 : slice 50 47 = true := by decide +kernel
end RainbowP5.Sweep
