module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c170 : chunk170.all (check row) := by decide +kernel
private theorem c171 : chunk171.all (check row) := by decide +kernel
private theorem c172 : chunk172.all (check row) := by decide +kernel
private theorem c173 : chunk173.all (check row) := by decide +kernel
private theorem c174 : chunk174.all (check row) := by decide +kernel
private theorem c175 : chunk175.all (check row) := by decide +kernel
private theorem c176 : chunk176.all (check row) := by decide +kernel
private theorem c177 : chunk177.all (check row) := by decide +kernel
private theorem c178 : chunk178.all (check row) := by decide +kernel
private theorem c179 : chunk179.all (check row) := by decide +kernel
theorem block17 : batch17.all (fun l => l.all (check row)) := by
  simp only [batch17, List.all_cons, List.all_nil, Bool.and_true, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179]
end Myers.Sampling.Row3
