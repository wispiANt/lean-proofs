module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym16 : symRow 16 = true := by decide +kernel
theorem sym17 : symRow 17 = true := by decide +kernel
theorem sym18 : symRow 18 = true := by decide +kernel
theorem sym19 : symRow 19 = true := by decide +kernel
end RainbowP5.Sweep
