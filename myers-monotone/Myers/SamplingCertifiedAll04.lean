module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c040 : joint chunk040 := by decide +kernel
private theorem c041 : joint chunk041 := by decide +kernel
private theorem c042 : joint chunk042 := by decide +kernel
private theorem c043 : joint chunk043 := by decide +kernel
private theorem c044 : joint chunk044 := by decide +kernel
private theorem c045 : joint chunk045 := by decide +kernel
private theorem c046 : joint chunk046 := by decide +kernel
private theorem c047 : joint chunk047 := by decide +kernel
private theorem c048 : joint chunk048 := by decide +kernel
private theorem c049 : joint chunk049 := by decide +kernel
theorem joint4 : batch4.all joint := by
  simp only [batch4, List.all_cons, List.all_nil, Bool.and_true, c040, c041, c042, c043, c044, c045, c046, c047, c048, c049]
theorem Row1.block4 : batch4.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint4
theorem Row2.block4 : batch4.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint4
theorem Row4.block4 : batch4.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint4
theorem Row5.block4 : batch4.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint4
theorem Row6.block4 : batch4.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint4
theorem Row7.block4 : batch4.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint4
theorem Row8.block4 : batch4.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint4
end Myers.Sampling
