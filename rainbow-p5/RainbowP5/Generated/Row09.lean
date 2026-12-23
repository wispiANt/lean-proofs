module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym36 : symRow 36 = true := by decide +kernel
theorem sym37 : symRow 37 = true := by decide +kernel
theorem sym38 : symRow 38 = true := by decide +kernel
theorem sym39 : symRow 39 = true := by decide +kernel
end RainbowP5.Sweep
