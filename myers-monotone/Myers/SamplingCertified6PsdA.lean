module

public import Myers.SamplingPSDJoin
public import Myers.SamplingStage6_1

@[expose] public section

namespace Myers.Sampling.Row6
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem tail_ok1 : Myers.Psd.psd 56 pivot1 tail1 = true := by decide +kernel
theorem valid1 : m1.ok := join72 sym1 upper_eq1 split1 tail_ok1
end Myers.Sampling.Row6
