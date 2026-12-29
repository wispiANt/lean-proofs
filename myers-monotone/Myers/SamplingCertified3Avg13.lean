module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c130 : chunk130.all (check row) := by decide +kernel
private theorem c131 : chunk131.all (check row) := by decide +kernel
private theorem c132 : chunk132.all (check row) := by decide +kernel
private theorem c133 : chunk133.all (check row) := by decide +kernel
private theorem c134 : chunk134.all (check row) := by decide +kernel
private theorem c135 : chunk135.all (check row) := by decide +kernel
private theorem c136 : chunk136.all (check row) := by decide +kernel
private theorem c137 : chunk137.all (check row) := by decide +kernel
private theorem c138 : chunk138.all (check row) := by decide +kernel
private theorem c139 : chunk139.all (check row) := by decide +kernel
theorem block13 : batch13.all (fun l => l.all (check row)) := by
  simp only [batch13, List.all_cons, List.all_nil, Bool.and_true, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139]
end Myers.Sampling.Row3
