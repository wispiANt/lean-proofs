module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_57_50 : slice 57 50 = true := by decide +kernel
theorem test_57_49 : slice 57 49 = true := by decide +kernel
theorem test_57_48 : slice 57 48 = true := by decide +kernel
end RainbowP5.Sweep
