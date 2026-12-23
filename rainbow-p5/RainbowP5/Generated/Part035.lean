module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_60_58 : slice 60 58 = true := by decide +kernel
theorem test_60_57 : slice 60 57 = true := by decide +kernel
end RainbowP5.Sweep
