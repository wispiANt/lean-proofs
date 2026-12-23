module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_60_45 : slice 60 45 = true := by decide +kernel
theorem test_60_44 : slice 60 44 = true := by decide +kernel
theorem test_60_43 : slice 60 43 = true := by decide +kernel
theorem test_60_42 : slice 60 42 = true := by decide +kernel
end RainbowP5.Sweep
