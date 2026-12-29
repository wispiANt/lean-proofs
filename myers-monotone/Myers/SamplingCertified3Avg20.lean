module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c200 : chunk200.all (check row) := by decide +kernel
private theorem c201 : chunk201.all (check row) := by decide +kernel
private theorem c202 : chunk202.all (check row) := by decide +kernel
private theorem c203 : chunk203.all (check row) := by decide +kernel
private theorem c204 : chunk204.all (check row) := by decide +kernel
private theorem c205 : chunk205.all (check row) := by decide +kernel
private theorem c206 : chunk206.all (check row) := by decide +kernel
private theorem c207 : chunk207.all (check row) := by decide +kernel
private theorem c208 : chunk208.all (check row) := by decide +kernel
private theorem c209 : chunk209.all (check row) := by decide +kernel
theorem block20 : batch20.all (fun l => l.all (check row)) := by
  simp only [batch20, List.all_cons, List.all_nil, Bool.and_true, c200, c201, c202, c203, c204, c205, c206, c207, c208, c209]
end Myers.Sampling.Row3
