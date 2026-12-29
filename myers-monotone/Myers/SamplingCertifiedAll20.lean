module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c200 : joint chunk200 := by decide +kernel
private theorem c201 : joint chunk201 := by decide +kernel
private theorem c202 : joint chunk202 := by decide +kernel
private theorem c203 : joint chunk203 := by decide +kernel
private theorem c204 : joint chunk204 := by decide +kernel
private theorem c205 : joint chunk205 := by decide +kernel
private theorem c206 : joint chunk206 := by decide +kernel
private theorem c207 : joint chunk207 := by decide +kernel
private theorem c208 : joint chunk208 := by decide +kernel
private theorem c209 : joint chunk209 := by decide +kernel
theorem joint20 : batch20.all joint := by
  simp only [batch20, List.all_cons, List.all_nil, Bool.and_true, c200, c201, c202, c203, c204, c205, c206, c207, c208, c209]
theorem Row1.block20 : batch20.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint20
theorem Row2.block20 : batch20.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint20
theorem Row4.block20 : batch20.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint20
theorem Row5.block20 : batch20.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint20
theorem Row6.block20 : batch20.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint20
theorem Row7.block20 : batch20.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint20
theorem Row8.block20 : batch20.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint20
end Myers.Sampling
