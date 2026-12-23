module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_57_53 : slice 57 53 = true := by decide +kernel
theorem test_57_52 : slice 57 52 = true := by decide +kernel
theorem test_57_51 : slice 57 51 = true := by decide +kernel
end RainbowP5.Sweep
