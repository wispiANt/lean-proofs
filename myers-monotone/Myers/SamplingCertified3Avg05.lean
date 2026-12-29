module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c050 : chunk050.all (check row) := by decide +kernel
private theorem c051 : chunk051.all (check row) := by decide +kernel
private theorem c052 : chunk052.all (check row) := by decide +kernel
private theorem c053 : chunk053.all (check row) := by decide +kernel
private theorem c054 : chunk054.all (check row) := by decide +kernel
private theorem c055 : chunk055.all (check row) := by decide +kernel
private theorem c056 : chunk056.all (check row) := by decide +kernel
private theorem c057 : chunk057.all (check row) := by decide +kernel
private theorem c058 : chunk058.all (check row) := by decide +kernel
private theorem c059 : chunk059.all (check row) := by decide +kernel
theorem block5 : batch5.all (fun l => l.all (check row)) := by
  simp only [batch5, List.all_cons, List.all_nil, Bool.and_true, c050, c051, c052, c053, c054, c055, c056, c057, c058, c059]
end Myers.Sampling.Row3
