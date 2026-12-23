module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym48 : symRow 48 = true := by decide +kernel
theorem sym49 : symRow 49 = true := by decide +kernel
theorem sym50 : symRow 50 = true := by decide +kernel
theorem sym51 : symRow 51 = true := by decide +kernel
end RainbowP5.Sweep
