module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_59_47 : slice 59 47 = true := by decide +kernel
theorem test_59_46 : slice 59 46 = true := by decide +kernel
theorem test_59_45 : slice 59 45 = true := by decide +kernel
theorem test_59_44 : slice 59 44 = true := by decide +kernel
end RainbowP5.Sweep
