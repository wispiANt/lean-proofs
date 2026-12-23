module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_56_48 : slice 56 48 = true := by decide +kernel
theorem test_56_47 : slice 56 47 = true := by decide +kernel
theorem test_56_46 : slice 56 46 = true := by decide +kernel
end RainbowP5.Sweep
