module

public import Myers.SamplingPSDJoin
public import Myers.SamplingStage5_2

@[expose] public section

namespace Myers.Sampling.Row5
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem tail_ok2 : Myers.Psd.psd 56 pivot2 tail2 = true := by decide +kernel
theorem valid2 : m2.ok := join72 sym2 upper_eq2 split2 tail_ok2
end Myers.Sampling.Row5
