module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym60 : symRow 60 = true := by decide +kernel
theorem sym61 : symRow 61 = true := by decide +kernel
theorem sym62 : symRow 62 = true := by decide +kernel
theorem sym63 : symRow 63 = true := by decide +kernel
end RainbowP5.Sweep
