module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c120 : chunk120.all (check row) := by decide +kernel
private theorem c121 : chunk121.all (check row) := by decide +kernel
private theorem c122 : chunk122.all (check row) := by decide +kernel
private theorem c123 : chunk123.all (check row) := by decide +kernel
private theorem c124 : chunk124.all (check row) := by decide +kernel
private theorem c125 : chunk125.all (check row) := by decide +kernel
private theorem c126 : chunk126.all (check row) := by decide +kernel
private theorem c127 : chunk127.all (check row) := by decide +kernel
private theorem c128 : chunk128.all (check row) := by decide +kernel
private theorem c129 : chunk129.all (check row) := by decide +kernel
theorem block12 : batch12.all (fun l => l.all (check row)) := by
  simp only [batch12, List.all_cons, List.all_nil, Bool.and_true, c120, c121, c122, c123, c124, c125, c126, c127, c128, c129]
end Myers.Sampling.Row3
