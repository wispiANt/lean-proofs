module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c060 : joint chunk060 := by decide +kernel
private theorem c061 : joint chunk061 := by decide +kernel
private theorem c062 : joint chunk062 := by decide +kernel
private theorem c063 : joint chunk063 := by decide +kernel
private theorem c064 : joint chunk064 := by decide +kernel
private theorem c065 : joint chunk065 := by decide +kernel
private theorem c066 : joint chunk066 := by decide +kernel
private theorem c067 : joint chunk067 := by decide +kernel
private theorem c068 : joint chunk068 := by decide +kernel
private theorem c069 : joint chunk069 := by decide +kernel
theorem joint6 : batch6.all joint := by
  simp only [batch6, List.all_cons, List.all_nil, Bool.and_true, c060, c061, c062, c063, c064, c065, c066, c067, c068, c069]
theorem Row1.block6 : batch6.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint6
theorem Row2.block6 : batch6.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint6
theorem Row4.block6 : batch6.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint6
theorem Row5.block6 : batch6.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint6
theorem Row6.block6 : batch6.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint6
theorem Row7.block6 : batch6.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint6
theorem Row8.block6 : batch6.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint6
end Myers.Sampling
