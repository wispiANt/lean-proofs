module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym24 : symRow 24 = true := by decide +kernel
theorem sym25 : symRow 25 = true := by decide +kernel
theorem sym26 : symRow 26 = true := by decide +kernel
theorem sym27 : symRow 27 = true := by decide +kernel
end RainbowP5.Sweep
