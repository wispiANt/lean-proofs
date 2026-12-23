module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_58_48 : slice 58 48 = true := by decide +kernel
theorem test_58_47 : slice 58 47 = true := by decide +kernel
theorem test_58_46 : slice 58 46 = true := by decide +kernel
end RainbowP5.Sweep
