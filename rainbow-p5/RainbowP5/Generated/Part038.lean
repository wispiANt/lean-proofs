module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_60_51 : slice 60 51 = true := by decide +kernel
theorem test_60_50 : slice 60 50 = true := by decide +kernel
theorem test_60_49 : slice 60 49 = true := by decide +kernel
end RainbowP5.Sweep
