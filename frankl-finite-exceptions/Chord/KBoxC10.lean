module

public import Chord.KBoxSound2

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Chord.AnalyticKernel.MeanBox

theorem k1Cover1H : coverG k₁test false 24 0 16384 1792 6912 [⟨1174405,0,2222981,2222982,1142947,76547,1048576⟩] = true := by decide +kernel

end Chord.AnalyticKernel.MeanBox
