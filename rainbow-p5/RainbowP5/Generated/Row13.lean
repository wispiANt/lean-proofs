module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym52 : symRow 52 = true := by decide +kernel
theorem sym53 : symRow 53 = true := by decide +kernel
theorem sym54 : symRow 54 = true := by decide +kernel
theorem sym55 : symRow 55 = true := by decide +kernel
end RainbowP5.Sweep
