module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_60_54 : slice 60 54 = true := by decide +kernel
theorem test_60_53 : slice 60 53 = true := by decide +kernel
theorem test_60_52 : slice 60 52 = true := by decide +kernel
end RainbowP5.Sweep
