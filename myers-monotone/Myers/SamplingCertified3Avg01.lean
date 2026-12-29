module

public import Myers.SamplingVerify
public import Myers.SamplingChunks
public import Myers.SamplingData3

@[expose] public section

namespace Myers.Sampling.Row3
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c010 : chunk010.all (check row) := by decide +kernel
private theorem c011 : chunk011.all (check row) := by decide +kernel
private theorem c012 : chunk012.all (check row) := by decide +kernel
private theorem c013 : chunk013.all (check row) := by decide +kernel
private theorem c014 : chunk014.all (check row) := by decide +kernel
private theorem c015 : chunk015.all (check row) := by decide +kernel
private theorem c016 : chunk016.all (check row) := by decide +kernel
private theorem c017 : chunk017.all (check row) := by decide +kernel
private theorem c018 : chunk018.all (check row) := by decide +kernel
private theorem c019 : chunk019.all (check row) := by decide +kernel
theorem block1 : batch1.all (fun l => l.all (check row)) := by
  simp only [batch1, List.all_cons, List.all_nil, Bool.and_true, c010, c011, c012, c013, c014, c015, c016, c017, c018, c019]
end Myers.Sampling.Row3
