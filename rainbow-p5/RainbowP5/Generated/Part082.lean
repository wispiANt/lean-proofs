module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_55_50 : slice 55 50 = true := by decide +kernel
theorem test_55_49 : slice 55 49 = true := by decide +kernel
theorem test_55_48 : slice 55 48 = true := by decide +kernel
end RainbowP5.Sweep
