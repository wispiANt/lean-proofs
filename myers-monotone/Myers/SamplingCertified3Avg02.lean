module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c020 : chunk020.all (check row) := by decide +kernel
private theorem c021 : chunk021.all (check row) := by decide +kernel
private theorem c022 : chunk022.all (check row) := by decide +kernel
private theorem c023 : chunk023.all (check row) := by decide +kernel
private theorem c024 : chunk024.all (check row) := by decide +kernel
private theorem c025 : chunk025.all (check row) := by decide +kernel
private theorem c026 : chunk026.all (check row) := by decide +kernel
private theorem c027 : chunk027.all (check row) := by decide +kernel
private theorem c028 : chunk028.all (check row) := by decide +kernel
private theorem c029 : chunk029.all (check row) := by decide +kernel
theorem block2 : batch2.all (fun l => l.all (check row)) := by
  simp only [batch2, List.all_cons, List.all_nil, Bool.and_true, c020, c021, c022, c023, c024, c025, c026, c027, c028, c029]
end Myers.Sampling.Row3
