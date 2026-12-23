module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym20 : symRow 20 = true := by decide +kernel
theorem sym21 : symRow 21 = true := by decide +kernel
theorem sym22 : symRow 22 = true := by decide +kernel
theorem sym23 : symRow 23 = true := by decide +kernel
end RainbowP5.Sweep
