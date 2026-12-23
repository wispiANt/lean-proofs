module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_42_41 : slice 42 41 = true := by decide +kernel
theorem test_42_40 : slice 42 40 = true := by decide +kernel
theorem test_42_39 : slice 42 39 = true := by decide +kernel
theorem test_42_38 : slice 42 38 = true := by decide +kernel
theorem test_42_37 : slice 42 37 = true := by decide +kernel
end RainbowP5.Sweep
