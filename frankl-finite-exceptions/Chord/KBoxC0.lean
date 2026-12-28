module

public import Chord.KBoxSound2

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Chord.AnalyticKernel.MeanBox

theorem k1Cover0L : coverG k₁test false 24 0 16384 0 1792 [⟨699051,349525,1747626,2097153,1492473,0,1740637⟩] = true := by decide +kernel

theorem k1Cover0H : coverG k₁test false 24 0 16384 0 1792 [⟨1174405,0,2222981,2222982,1142947,0,1740637⟩] = true := by decide +kernel

theorem k1Cover2L : coverG k₁test false 24 0 16384 6912 8192 [⟨699051,349525,1747626,2097153,1492473,524288,0⟩] = true := by decide +kernel

theorem k1Cover2H : coverG k₁test false 24 0 16384 6912 8192 [⟨1174405,0,2222981,2222982,1142947,524288,0⟩] = true := by decide +kernel

end Chord.AnalyticKernel.MeanBox
