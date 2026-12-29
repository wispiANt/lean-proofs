module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c140 : chunk140.all (check row) := by decide +kernel
private theorem c141 : chunk141.all (check row) := by decide +kernel
private theorem c142 : chunk142.all (check row) := by decide +kernel
private theorem c143 : chunk143.all (check row) := by decide +kernel
private theorem c144 : chunk144.all (check row) := by decide +kernel
private theorem c145 : chunk145.all (check row) := by decide +kernel
private theorem c146 : chunk146.all (check row) := by decide +kernel
private theorem c147 : chunk147.all (check row) := by decide +kernel
private theorem c148 : chunk148.all (check row) := by decide +kernel
private theorem c149 : chunk149.all (check row) := by decide +kernel
theorem block14 : batch14.all (fun l => l.all (check row)) := by
  simp only [batch14, List.all_cons, List.all_nil, Bool.and_true, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149]
end Myers.Sampling.Row3
