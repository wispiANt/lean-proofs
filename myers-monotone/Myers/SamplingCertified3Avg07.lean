module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c070 : chunk070.all (check row) := by decide +kernel
private theorem c071 : chunk071.all (check row) := by decide +kernel
private theorem c072 : chunk072.all (check row) := by decide +kernel
private theorem c073 : chunk073.all (check row) := by decide +kernel
private theorem c074 : chunk074.all (check row) := by decide +kernel
private theorem c075 : chunk075.all (check row) := by decide +kernel
private theorem c076 : chunk076.all (check row) := by decide +kernel
private theorem c077 : chunk077.all (check row) := by decide +kernel
private theorem c078 : chunk078.all (check row) := by decide +kernel
private theorem c079 : chunk079.all (check row) := by decide +kernel
theorem block7 : batch7.all (fun l => l.all (check row)) := by
  simp only [batch7, List.all_cons, List.all_nil, Bool.and_true, c070, c071, c072, c073, c074, c075, c076, c077, c078, c079]
end Myers.Sampling.Row3
