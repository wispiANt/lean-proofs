module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_56_41 : slice 56 41 = true := by decide +kernel
theorem test_56_40 : slice 56 40 = true := by decide +kernel
theorem test_56_39 : slice 56 39 = true := by decide +kernel
theorem test_56_38 : slice 56 38 = true := by decide +kernel
theorem test_56_37 : slice 56 37 = true := by decide +kernel
end RainbowP5.Sweep
