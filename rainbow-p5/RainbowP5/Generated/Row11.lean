module

public import RainbowP5.Row

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem sym44 : symRow 44 = true := by decide +kernel
theorem sym45 : symRow 45 = true := by decide +kernel
theorem sym46 : symRow 46 = true := by decide +kernel
theorem sym47 : symRow 47 = true := by decide +kernel
end RainbowP5.Sweep
