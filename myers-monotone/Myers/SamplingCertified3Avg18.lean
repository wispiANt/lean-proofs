module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c180 : chunk180.all (check row) := by decide +kernel
private theorem c181 : chunk181.all (check row) := by decide +kernel
private theorem c182 : chunk182.all (check row) := by decide +kernel
private theorem c183 : chunk183.all (check row) := by decide +kernel
private theorem c184 : chunk184.all (check row) := by decide +kernel
private theorem c185 : chunk185.all (check row) := by decide +kernel
private theorem c186 : chunk186.all (check row) := by decide +kernel
private theorem c187 : chunk187.all (check row) := by decide +kernel
private theorem c188 : chunk188.all (check row) := by decide +kernel
private theorem c189 : chunk189.all (check row) := by decide +kernel
theorem block18 : batch18.all (fun l => l.all (check row)) := by
  simp only [batch18, List.all_cons, List.all_nil, Bool.and_true, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189]
end Myers.Sampling.Row3
