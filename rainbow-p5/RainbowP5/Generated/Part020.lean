module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_62_41 : slice 62 41 = true := by decide +kernel
theorem test_62_40 : slice 62 40 = true := by decide +kernel
theorem test_62_39 : slice 62 39 = true := by decide +kernel
theorem test_62_38 : slice 62 38 = true := by decide +kernel
theorem test_62_37 : slice 62 37 = true := by decide +kernel
end RainbowP5.Sweep
