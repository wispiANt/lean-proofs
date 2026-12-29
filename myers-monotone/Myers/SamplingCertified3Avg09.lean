module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c090 : chunk090.all (check row) := by decide +kernel
private theorem c091 : chunk091.all (check row) := by decide +kernel
private theorem c092 : chunk092.all (check row) := by decide +kernel
private theorem c093 : chunk093.all (check row) := by decide +kernel
private theorem c094 : chunk094.all (check row) := by decide +kernel
private theorem c095 : chunk095.all (check row) := by decide +kernel
private theorem c096 : chunk096.all (check row) := by decide +kernel
private theorem c097 : chunk097.all (check row) := by decide +kernel
private theorem c098 : chunk098.all (check row) := by decide +kernel
private theorem c099 : chunk099.all (check row) := by decide +kernel
theorem block9 : batch9.all (fun l => l.all (check row)) := by
  simp only [batch9, List.all_cons, List.all_nil, Bool.and_true, c090, c091, c092, c093, c094, c095, c096, c097, c098, c099]
end Myers.Sampling.Row3
