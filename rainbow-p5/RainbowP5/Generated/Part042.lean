module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_60_36 : slice 60 36 = true := by decide +kernel
theorem test_60_35 : slice 60 35 = true := by decide +kernel
theorem test_60_34 : slice 60 34 = true := by decide +kernel
theorem test_60_33 : slice 60 33 = true := by decide +kernel
theorem test_60_32 : slice 60 32 = true := by decide +kernel
theorem test_60_31 : slice 60 31 = true := by decide +kernel
theorem test_60_30 : slice 60 30 = true := by decide +kernel
end RainbowP5.Sweep
