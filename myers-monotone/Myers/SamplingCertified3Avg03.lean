module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c030 : chunk030.all (check row) := by decide +kernel
private theorem c031 : chunk031.all (check row) := by decide +kernel
private theorem c032 : chunk032.all (check row) := by decide +kernel
private theorem c033 : chunk033.all (check row) := by decide +kernel
private theorem c034 : chunk034.all (check row) := by decide +kernel
private theorem c035 : chunk035.all (check row) := by decide +kernel
private theorem c036 : chunk036.all (check row) := by decide +kernel
private theorem c037 : chunk037.all (check row) := by decide +kernel
private theorem c038 : chunk038.all (check row) := by decide +kernel
private theorem c039 : chunk039.all (check row) := by decide +kernel
theorem block3 : batch3.all (fun l => l.all (check row)) := by
  simp only [batch3, List.all_cons, List.all_nil, Bool.and_true, c030, c031, c032, c033, c034, c035, c036, c037, c038, c039]
end Myers.Sampling.Row3
