module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_62_48 : slice 62 48 = true := by decide +kernel
theorem test_62_47 : slice 62 47 = true := by decide +kernel
theorem test_62_46 : slice 62 46 = true := by decide +kernel
end RainbowP5.Sweep
