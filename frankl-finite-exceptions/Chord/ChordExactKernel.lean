module

public import Chord.MeanBoxMean
public import Chord.ChordVarianceNoECTables

@[expose] public section

namespace Chord.AnalyticKernel

theorem chordKernelCondition : ChordKernelCondition :=
  chordKernelCondition_of_curvature fun d _ => MeanBox.chordVarianceRangeEstimates d

end Chord.AnalyticKernel
