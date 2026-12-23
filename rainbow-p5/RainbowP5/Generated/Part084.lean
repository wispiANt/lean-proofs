module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_55_43 : slice 55 43 = true := by decide +kernel
theorem test_55_42 : slice 55 42 = true := by decide +kernel
theorem test_55_41 : slice 55 41 = true := by decide +kernel
theorem test_55_40 : slice 55 40 = true := by decide +kernel
end RainbowP5.Sweep
