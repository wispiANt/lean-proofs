module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c190 : chunk190.all (check row) := by decide +kernel
private theorem c191 : chunk191.all (check row) := by decide +kernel
private theorem c192 : chunk192.all (check row) := by decide +kernel
private theorem c193 : chunk193.all (check row) := by decide +kernel
private theorem c194 : chunk194.all (check row) := by decide +kernel
private theorem c195 : chunk195.all (check row) := by decide +kernel
private theorem c196 : chunk196.all (check row) := by decide +kernel
private theorem c197 : chunk197.all (check row) := by decide +kernel
private theorem c198 : chunk198.all (check row) := by decide +kernel
private theorem c199 : chunk199.all (check row) := by decide +kernel
theorem block19 : batch19.all (fun l => l.all (check row)) := by
  simp only [batch19, List.all_cons, List.all_nil, Bool.and_true, c190, c191, c192, c193, c194, c195, c196, c197, c198, c199]
end Myers.Sampling.Row3
