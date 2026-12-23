module

public import RainbowP5.Sweep

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem test_44_40 : slice 44 40 = true := by decide +kernel
theorem test_44_39 : slice 44 39 = true := by decide +kernel
theorem test_44_38 : slice 44 38 = true := by decide +kernel
theorem test_44_37 : slice 44 37 = true := by decide +kernel
theorem test_44_36 : slice 44 36 = true := by decide +kernel
end RainbowP5.Sweep
