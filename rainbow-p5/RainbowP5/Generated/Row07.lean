module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym28 : symRow 28 = true := by decide +kernel
theorem sym29 : symRow 29 = true := by decide +kernel
theorem sym30 : symRow 30 = true := by decide +kernel
theorem sym31 : symRow 31 = true := by decide +kernel
end RainbowP5.Sweep
