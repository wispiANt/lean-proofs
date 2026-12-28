module

public import Chord.KBoxSound2

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Chord.AnalyticKernel.MeanBox

theorem k2Cover1L512 : coverG k₂test false 24 512 768 1792 6912 [⟨699051,349525,1747626,2097153,1492473,76547,1048576⟩] = true := by decide +kernel

theorem k2Cover1L768 : coverG k₂test false 24 768 1280 1792 6912 [⟨699051,349525,1747626,2097153,1492473,76547,1048576⟩] = true := by decide +kernel

end Chord.AnalyticKernel.MeanBox
