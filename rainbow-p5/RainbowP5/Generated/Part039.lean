module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_60_48 : slice 60 48 = true := by decide +kernel
theorem test_60_47 : slice 60 47 = true := by decide +kernel
theorem test_60_46 : slice 60 46 = true := by decide +kernel
end RainbowP5.Sweep
