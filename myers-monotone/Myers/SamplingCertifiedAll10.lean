module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c100 : joint chunk100 := by decide +kernel
private theorem c101 : joint chunk101 := by decide +kernel
private theorem c102 : joint chunk102 := by decide +kernel
private theorem c103 : joint chunk103 := by decide +kernel
private theorem c104 : joint chunk104 := by decide +kernel
private theorem c105 : joint chunk105 := by decide +kernel
private theorem c106 : joint chunk106 := by decide +kernel
private theorem c107 : joint chunk107 := by decide +kernel
private theorem c108 : joint chunk108 := by decide +kernel
private theorem c109 : joint chunk109 := by decide +kernel
theorem joint10 : batch10.all joint := by
  simp only [batch10, List.all_cons, List.all_nil, Bool.and_true, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109]
theorem Row1.block10 : batch10.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint10
theorem Row2.block10 : batch10.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint10
theorem Row4.block10 : batch10.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint10
theorem Row5.block10 : batch10.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint10
theorem Row6.block10 : batch10.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint10
theorem Row7.block10 : batch10.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint10
theorem Row8.block10 : batch10.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint10
end Myers.Sampling
