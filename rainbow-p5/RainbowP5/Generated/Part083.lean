module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_55_47 : slice 55 47 = true := by decide +kernel
theorem test_55_46 : slice 55 46 = true := by decide +kernel
theorem test_55_45 : slice 55 45 = true := by decide +kernel
theorem test_55_44 : slice 55 44 = true := by decide +kernel
end RainbowP5.Sweep
