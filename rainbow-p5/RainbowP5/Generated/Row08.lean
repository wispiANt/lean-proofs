module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym32 : symRow 32 = true := by decide +kernel
theorem sym33 : symRow 33 = true := by decide +kernel
theorem sym34 : symRow 34 = true := by decide +kernel
theorem sym35 : symRow 35 = true := by decide +kernel
end RainbowP5.Sweep
