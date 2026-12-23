module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_44_44 : slice 44 44 = true := by decide +kernel
theorem test_44_43 : slice 44 43 = true := by decide +kernel
theorem test_44_42 : slice 44 42 = true := by decide +kernel
theorem test_44_41 : slice 44 41 = true := by decide +kernel
end RainbowP5.Sweep
