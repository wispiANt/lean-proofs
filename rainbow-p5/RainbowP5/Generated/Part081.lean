module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_55_53 : slice 55 53 = true := by decide +kernel
theorem test_55_52 : slice 55 52 = true := by decide +kernel
theorem test_55_51 : slice 55 51 = true := by decide +kernel
end RainbowP5.Sweep
