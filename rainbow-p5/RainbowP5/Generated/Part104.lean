module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_52_43 : slice 52 43 = true := by decide +kernel
theorem test_52_42 : slice 52 42 = true := by decide +kernel
theorem test_52_41 : slice 52 41 = true := by decide +kernel
theorem test_52_40 : slice 52 40 = true := by decide +kernel
end RainbowP5.Sweep
