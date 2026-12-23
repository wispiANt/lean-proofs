module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym40 : symRow 40 = true := by decide +kernel
theorem sym41 : symRow 41 = true := by decide +kernel
theorem sym42 : symRow 42 = true := by decide +kernel
theorem sym43 : symRow 43 = true := by decide +kernel
end RainbowP5.Sweep
