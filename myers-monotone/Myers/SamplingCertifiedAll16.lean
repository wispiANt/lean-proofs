module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c160 : joint chunk160 := by decide +kernel
private theorem c161 : joint chunk161 := by decide +kernel
private theorem c162 : joint chunk162 := by decide +kernel
private theorem c163 : joint chunk163 := by decide +kernel
private theorem c164 : joint chunk164 := by decide +kernel
private theorem c165 : joint chunk165 := by decide +kernel
private theorem c166 : joint chunk166 := by decide +kernel
private theorem c167 : joint chunk167 := by decide +kernel
private theorem c168 : joint chunk168 := by decide +kernel
private theorem c169 : joint chunk169 := by decide +kernel
theorem joint16 : batch16.all joint := by
  simp only [batch16, List.all_cons, List.all_nil, Bool.and_true, c160, c161, c162, c163, c164, c165, c166, c167, c168, c169]
theorem Row1.block16 : batch16.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint16
theorem Row2.block16 : batch16.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint16
theorem Row4.block16 : batch16.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint16
theorem Row5.block16 : batch16.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint16
theorem Row6.block16 : batch16.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint16
theorem Row7.block16 : batch16.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint16
theorem Row8.block16 : batch16.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint16
end Myers.Sampling
