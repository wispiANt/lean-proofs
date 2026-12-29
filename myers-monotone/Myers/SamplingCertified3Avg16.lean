module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c160 : chunk160.all (check row) := by decide +kernel
private theorem c161 : chunk161.all (check row) := by decide +kernel
private theorem c162 : chunk162.all (check row) := by decide +kernel
private theorem c163 : chunk163.all (check row) := by decide +kernel
private theorem c164 : chunk164.all (check row) := by decide +kernel
private theorem c165 : chunk165.all (check row) := by decide +kernel
private theorem c166 : chunk166.all (check row) := by decide +kernel
private theorem c167 : chunk167.all (check row) := by decide +kernel
private theorem c168 : chunk168.all (check row) := by decide +kernel
private theorem c169 : chunk169.all (check row) := by decide +kernel
theorem block16 : batch16.all (fun l => l.all (check row)) := by
  simp only [batch16, List.all_cons, List.all_nil, Bool.and_true, c160, c161, c162, c163, c164, c165, c166, c167, c168, c169]
end Myers.Sampling.Row3
