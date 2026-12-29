module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c150 : chunk150.all (check row) := by decide +kernel
private theorem c151 : chunk151.all (check row) := by decide +kernel
private theorem c152 : chunk152.all (check row) := by decide +kernel
private theorem c153 : chunk153.all (check row) := by decide +kernel
private theorem c154 : chunk154.all (check row) := by decide +kernel
private theorem c155 : chunk155.all (check row) := by decide +kernel
private theorem c156 : chunk156.all (check row) := by decide +kernel
private theorem c157 : chunk157.all (check row) := by decide +kernel
private theorem c158 : chunk158.all (check row) := by decide +kernel
private theorem c159 : chunk159.all (check row) := by decide +kernel
theorem block15 : batch15.all (fun l => l.all (check row)) := by
  simp only [batch15, List.all_cons, List.all_nil, Bool.and_true, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159]
end Myers.Sampling.Row3
