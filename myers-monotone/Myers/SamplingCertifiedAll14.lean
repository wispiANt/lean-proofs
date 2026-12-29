module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c140 : joint chunk140 := by decide +kernel
private theorem c141 : joint chunk141 := by decide +kernel
private theorem c142 : joint chunk142 := by decide +kernel
private theorem c143 : joint chunk143 := by decide +kernel
private theorem c144 : joint chunk144 := by decide +kernel
private theorem c145 : joint chunk145 := by decide +kernel
private theorem c146 : joint chunk146 := by decide +kernel
private theorem c147 : joint chunk147 := by decide +kernel
private theorem c148 : joint chunk148 := by decide +kernel
private theorem c149 : joint chunk149 := by decide +kernel
theorem joint14 : batch14.all joint := by
  simp only [batch14, List.all_cons, List.all_nil, Bool.and_true, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149]
theorem Row1.block14 : batch14.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint14
theorem Row2.block14 : batch14.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint14
theorem Row4.block14 : batch14.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint14
theorem Row5.block14 : batch14.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint14
theorem Row6.block14 : batch14.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint14
theorem Row7.block14 : batch14.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint14
theorem Row8.block14 : batch14.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint14
end Myers.Sampling
