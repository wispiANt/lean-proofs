module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_48_47 : slice 48 47 = true := by decide +kernel
theorem test_48_46 : slice 48 46 = true := by decide +kernel
theorem test_48_45 : slice 48 45 = true := by decide +kernel
theorem test_48_44 : slice 48 44 = true := by decide +kernel
end RainbowP5.Sweep
