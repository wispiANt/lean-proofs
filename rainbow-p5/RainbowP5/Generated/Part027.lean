module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_61_53 : slice 61 53 = true := by decide +kernel
theorem test_61_52 : slice 61 52 = true := by decide +kernel
theorem test_61_51 : slice 61 51 = true := by decide +kernel
end RainbowP5.Sweep
