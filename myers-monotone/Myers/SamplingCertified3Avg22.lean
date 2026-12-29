module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c220 : chunk220.all (check row) := by decide +kernel
private theorem c221 : chunk221.all (check row) := by decide +kernel
private theorem c222 : chunk222.all (check row) := by decide +kernel
private theorem c223 : chunk223.all (check row) := by decide +kernel
private theorem c224 : chunk224.all (check row) := by decide +kernel
private theorem c225 : chunk225.all (check row) := by decide +kernel
private theorem c226 : chunk226.all (check row) := by decide +kernel
private theorem c227 : chunk227.all (check row) := by decide +kernel
private theorem c228 : chunk228.all (check row) := by decide +kernel
private theorem c229 : chunk229.all (check row) := by decide +kernel
theorem block22 : batch22.all (fun l => l.all (check row)) := by
  simp only [batch22, List.all_cons, List.all_nil, Bool.and_true, c220, c221, c222, c223, c224, c225, c226, c227, c228, c229]
end Myers.Sampling.Row3
