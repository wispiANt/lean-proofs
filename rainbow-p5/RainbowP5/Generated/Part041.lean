module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_60_41 : slice 60 41 = true := by decide +kernel
theorem test_60_40 : slice 60 40 = true := by decide +kernel
theorem test_60_39 : slice 60 39 = true := by decide +kernel
theorem test_60_38 : slice 60 38 = true := by decide +kernel
theorem test_60_37 : slice 60 37 = true := by decide +kernel
end RainbowP5.Sweep
