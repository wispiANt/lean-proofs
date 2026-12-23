module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_52_47 : slice 52 47 = true := by decide +kernel
theorem test_52_46 : slice 52 46 = true := by decide +kernel
theorem test_52_45 : slice 52 45 = true := by decide +kernel
theorem test_52_44 : slice 52 44 = true := by decide +kernel
end RainbowP5.Sweep
