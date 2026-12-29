module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c080 : chunk080.all (check row) := by decide +kernel
private theorem c081 : chunk081.all (check row) := by decide +kernel
private theorem c082 : chunk082.all (check row) := by decide +kernel
private theorem c083 : chunk083.all (check row) := by decide +kernel
private theorem c084 : chunk084.all (check row) := by decide +kernel
private theorem c085 : chunk085.all (check row) := by decide +kernel
private theorem c086 : chunk086.all (check row) := by decide +kernel
private theorem c087 : chunk087.all (check row) := by decide +kernel
private theorem c088 : chunk088.all (check row) := by decide +kernel
private theorem c089 : chunk089.all (check row) := by decide +kernel
theorem block8 : batch8.all (fun l => l.all (check row)) := by
  simp only [batch8, List.all_cons, List.all_nil, Bool.and_true, c080, c081, c082, c083, c084, c085, c086, c087, c088, c089]
end Myers.Sampling.Row3
