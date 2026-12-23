module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_47_42 : slice 47 42 = true := by decide +kernel
theorem test_47_41 : slice 47 41 = true := by decide +kernel
theorem test_47_40 : slice 47 40 = true := by decide +kernel
theorem test_47_39 : slice 47 39 = true := by decide +kernel
theorem test_47_38 : slice 47 38 = true := by decide +kernel
end RainbowP5.Sweep
