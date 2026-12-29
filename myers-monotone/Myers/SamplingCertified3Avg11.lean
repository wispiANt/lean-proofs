module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c110 : chunk110.all (check row) := by decide +kernel
private theorem c111 : chunk111.all (check row) := by decide +kernel
private theorem c112 : chunk112.all (check row) := by decide +kernel
private theorem c113 : chunk113.all (check row) := by decide +kernel
private theorem c114 : chunk114.all (check row) := by decide +kernel
private theorem c115 : chunk115.all (check row) := by decide +kernel
private theorem c116 : chunk116.all (check row) := by decide +kernel
private theorem c117 : chunk117.all (check row) := by decide +kernel
private theorem c118 : chunk118.all (check row) := by decide +kernel
private theorem c119 : chunk119.all (check row) := by decide +kernel
theorem block11 : batch11.all (fun l => l.all (check row)) := by
  simp only [batch11, List.all_cons, List.all_nil, Bool.and_true, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119]
end Myers.Sampling.Row3
