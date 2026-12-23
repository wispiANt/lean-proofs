module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym12 : symRow 12 = true := by decide +kernel
theorem sym13 : symRow 13 = true := by decide +kernel
theorem sym14 : symRow 14 = true := by decide +kernel
theorem sym15 : symRow 15 = true := by decide +kernel
end RainbowP5.Sweep
