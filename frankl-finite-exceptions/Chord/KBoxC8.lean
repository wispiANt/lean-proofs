module

public import Chord.KBoxSound2

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Chord.AnalyticKernel.MeanBox

theorem k2Cover1L1280 : coverG k₂test false 24 1280 2048 1792 6912 [⟨699051,349525,1747626,2097153,1492473,76547,1048576⟩] = true := by decide +kernel

theorem k2Cover1L2048 : coverG k₂test false 24 2048 3072 1792 6912 [⟨699051,349525,1747626,2097153,1492473,76547,1048576⟩] = true := by decide +kernel

end Chord.AnalyticKernel.MeanBox
