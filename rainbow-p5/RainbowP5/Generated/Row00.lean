module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym0 : symRow 0 = true := by decide +kernel
theorem sym1 : symRow 1 = true := by decide +kernel
theorem sym2 : symRow 2 = true := by decide +kernel
theorem sym3 : symRow 3 = true := by decide +kernel
end RainbowP5.Sweep
