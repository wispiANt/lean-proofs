module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_57_55 : slice 57 55 = true := by decide +kernel
theorem test_57_54 : slice 57 54 = true := by decide +kernel
end RainbowP5.Sweep
