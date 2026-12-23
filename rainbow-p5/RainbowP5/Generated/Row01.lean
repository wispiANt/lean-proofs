module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym4 : symRow 4 = true := by decide +kernel
theorem sym5 : symRow 5 = true := by decide +kernel
theorem sym6 : symRow 6 = true := by decide +kernel
theorem sym7 : symRow 7 = true := by decide +kernel
end RainbowP5.Sweep
