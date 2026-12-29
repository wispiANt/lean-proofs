module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c090 : joint chunk090 := by decide +kernel
private theorem c091 : joint chunk091 := by decide +kernel
private theorem c092 : joint chunk092 := by decide +kernel
private theorem c093 : joint chunk093 := by decide +kernel
private theorem c094 : joint chunk094 := by decide +kernel
private theorem c095 : joint chunk095 := by decide +kernel
private theorem c096 : joint chunk096 := by decide +kernel
private theorem c097 : joint chunk097 := by decide +kernel
private theorem c098 : joint chunk098 := by decide +kernel
private theorem c099 : joint chunk099 := by decide +kernel
theorem joint9 : batch9.all joint := by
  simp only [batch9, List.all_cons, List.all_nil, Bool.and_true, c090, c091, c092, c093, c094, c095, c096, c097, c098, c099]
theorem Row1.block9 : batch9.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint9
theorem Row2.block9 : batch9.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint9
theorem Row4.block9 : batch9.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint9
theorem Row5.block9 : batch9.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint9
theorem Row6.block9 : batch9.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint9
theorem Row7.block9 : batch9.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint9
theorem Row8.block9 : batch9.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint9
end Myers.Sampling
