module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c000 : chunk000.all (check row) := by decide +kernel
private theorem c001 : chunk001.all (check row) := by decide +kernel
private theorem c002 : chunk002.all (check row) := by decide +kernel
private theorem c003 : chunk003.all (check row) := by decide +kernel
private theorem c004 : chunk004.all (check row) := by decide +kernel
private theorem c005 : chunk005.all (check row) := by decide +kernel
private theorem c006 : chunk006.all (check row) := by decide +kernel
private theorem c007 : chunk007.all (check row) := by decide +kernel
private theorem c008 : chunk008.all (check row) := by decide +kernel
private theorem c009 : chunk009.all (check row) := by decide +kernel
theorem block0 : batch0.all (fun l => l.all (check row)) := by
  simp only [batch0, List.all_cons, List.all_nil, Bool.and_true, c000, c001, c002, c003, c004, c005, c006, c007, c008, c009]
end Myers.Sampling.Row3
