module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c010 : joint chunk010 := by decide +kernel
private theorem c011 : joint chunk011 := by decide +kernel
private theorem c012 : joint chunk012 := by decide +kernel
private theorem c013 : joint chunk013 := by decide +kernel
private theorem c014 : joint chunk014 := by decide +kernel
private theorem c015 : joint chunk015 := by decide +kernel
private theorem c016 : joint chunk016 := by decide +kernel
private theorem c017 : joint chunk017 := by decide +kernel
private theorem c018 : joint chunk018 := by decide +kernel
private theorem c019 : joint chunk019 := by decide +kernel
theorem joint1 : batch1.all joint := by
  simp only [batch1, List.all_cons, List.all_nil, Bool.and_true, c010, c011, c012, c013, c014, c015, c016, c017, c018, c019]
theorem Row1.block1 : batch1.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint1
theorem Row2.block1 : batch1.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint1
theorem Row4.block1 : batch1.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint1
theorem Row5.block1 : batch1.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint1
theorem Row6.block1 : batch1.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint1
theorem Row7.block1 : batch1.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint1
theorem Row8.block1 : batch1.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint1
end Myers.Sampling
