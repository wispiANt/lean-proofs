module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c000 : joint chunk000 := by decide +kernel
private theorem c001 : joint chunk001 := by decide +kernel
private theorem c002 : joint chunk002 := by decide +kernel
private theorem c003 : joint chunk003 := by decide +kernel
private theorem c004 : joint chunk004 := by decide +kernel
private theorem c005 : joint chunk005 := by decide +kernel
private theorem c006 : joint chunk006 := by decide +kernel
private theorem c007 : joint chunk007 := by decide +kernel
private theorem c008 : joint chunk008 := by decide +kernel
private theorem c009 : joint chunk009 := by decide +kernel
theorem joint0 : batch0.all joint := by
  simp only [batch0, List.all_cons, List.all_nil, Bool.and_true, c000, c001, c002, c003, c004, c005, c006, c007, c008, c009]
theorem Row1.block0 : batch0.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint0
theorem Row2.block0 : batch0.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint0
theorem Row4.block0 : batch0.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint0
theorem Row5.block0 : batch0.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint0
theorem Row6.block0 : batch0.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint0
theorem Row7.block0 : batch0.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint0
theorem Row8.block0 : batch0.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint0
end Myers.Sampling
