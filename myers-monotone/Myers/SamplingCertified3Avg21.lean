module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c210 : chunk210.all (check row) := by decide +kernel
private theorem c211 : chunk211.all (check row) := by decide +kernel
private theorem c212 : chunk212.all (check row) := by decide +kernel
private theorem c213 : chunk213.all (check row) := by decide +kernel
private theorem c214 : chunk214.all (check row) := by decide +kernel
private theorem c215 : chunk215.all (check row) := by decide +kernel
private theorem c216 : chunk216.all (check row) := by decide +kernel
private theorem c217 : chunk217.all (check row) := by decide +kernel
private theorem c218 : chunk218.all (check row) := by decide +kernel
private theorem c219 : chunk219.all (check row) := by decide +kernel
theorem block21 : batch21.all (fun l => l.all (check row)) := by
  simp only [batch21, List.all_cons, List.all_nil, Bool.and_true, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219]
end Myers.Sampling.Row3
