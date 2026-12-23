module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_52_50 : slice 52 50 = true := by decide +kernel
theorem test_52_49 : slice 52 49 = true := by decide +kernel
theorem test_52_48 : slice 52 48 = true := by decide +kernel
end RainbowP5.Sweep
