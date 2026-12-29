module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c100 : chunk100.all (check row) := by decide +kernel
private theorem c101 : chunk101.all (check row) := by decide +kernel
private theorem c102 : chunk102.all (check row) := by decide +kernel
private theorem c103 : chunk103.all (check row) := by decide +kernel
private theorem c104 : chunk104.all (check row) := by decide +kernel
private theorem c105 : chunk105.all (check row) := by decide +kernel
private theorem c106 : chunk106.all (check row) := by decide +kernel
private theorem c107 : chunk107.all (check row) := by decide +kernel
private theorem c108 : chunk108.all (check row) := by decide +kernel
private theorem c109 : chunk109.all (check row) := by decide +kernel
theorem block10 : batch10.all (fun l => l.all (check row)) := by
  simp only [batch10, List.all_cons, List.all_nil, Bool.and_true, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109]
end Myers.Sampling.Row3
