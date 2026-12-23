module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym8 : symRow 8 = true := by decide +kernel
theorem sym9 : symRow 9 = true := by decide +kernel
theorem sym10 : symRow 10 = true := by decide +kernel
theorem sym11 : symRow 11 = true := by decide +kernel
end RainbowP5.Sweep
