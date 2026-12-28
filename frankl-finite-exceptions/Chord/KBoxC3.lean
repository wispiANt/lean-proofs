module

public import Chord.KBoxSound2

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Chord.AnalyticKernel.MeanBox

theorem k2Cover0L256 : coverG k₂test false 24 256 384 0 1792 [⟨699051,349525,1747626,2097153,1492473,0,1740637⟩] = true := by decide +kernel

theorem k2Cover0L384 : coverG k₂test false 24 384 768 0 1792 [⟨699051,349525,1747626,2097153,1492473,0,1740637⟩] = true := by decide +kernel

end Chord.AnalyticKernel.MeanBox
