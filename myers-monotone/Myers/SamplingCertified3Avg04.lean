module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c040 : chunk040.all (check row) := by decide +kernel
private theorem c041 : chunk041.all (check row) := by decide +kernel
private theorem c042 : chunk042.all (check row) := by decide +kernel
private theorem c043 : chunk043.all (check row) := by decide +kernel
private theorem c044 : chunk044.all (check row) := by decide +kernel
private theorem c045 : chunk045.all (check row) := by decide +kernel
private theorem c046 : chunk046.all (check row) := by decide +kernel
private theorem c047 : chunk047.all (check row) := by decide +kernel
private theorem c048 : chunk048.all (check row) := by decide +kernel
private theorem c049 : chunk049.all (check row) := by decide +kernel
theorem block4 : batch4.all (fun l => l.all (check row)) := by
  simp only [batch4, List.all_cons, List.all_nil, Bool.and_true, c040, c041, c042, c043, c044, c045, c046, c047, c048, c049]
end Myers.Sampling.Row3
