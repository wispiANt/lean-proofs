module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c060 : chunk060.all (check row) := by decide +kernel
private theorem c061 : chunk061.all (check row) := by decide +kernel
private theorem c062 : chunk062.all (check row) := by decide +kernel
private theorem c063 : chunk063.all (check row) := by decide +kernel
private theorem c064 : chunk064.all (check row) := by decide +kernel
private theorem c065 : chunk065.all (check row) := by decide +kernel
private theorem c066 : chunk066.all (check row) := by decide +kernel
private theorem c067 : chunk067.all (check row) := by decide +kernel
private theorem c068 : chunk068.all (check row) := by decide +kernel
private theorem c069 : chunk069.all (check row) := by decide +kernel
theorem block6 : batch6.all (fun l => l.all (check row)) := by
  simp only [batch6, List.all_cons, List.all_nil, Bool.and_true, c060, c061, c062, c063, c064, c065, c066, c067, c068, c069]
end Myers.Sampling.Row3
