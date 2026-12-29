module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c050 : joint chunk050 := by decide +kernel
private theorem c051 : joint chunk051 := by decide +kernel
private theorem c052 : joint chunk052 := by decide +kernel
private theorem c053 : joint chunk053 := by decide +kernel
private theorem c054 : joint chunk054 := by decide +kernel
private theorem c055 : joint chunk055 := by decide +kernel
private theorem c056 : joint chunk056 := by decide +kernel
private theorem c057 : joint chunk057 := by decide +kernel
private theorem c058 : joint chunk058 := by decide +kernel
private theorem c059 : joint chunk059 := by decide +kernel
theorem joint5 : batch5.all joint := by
  simp only [batch5, List.all_cons, List.all_nil, Bool.and_true, c050, c051, c052, c053, c054, c055, c056, c057, c058, c059]
theorem Row1.block5 : batch5.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint5
theorem Row2.block5 : batch5.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint5
theorem Row4.block5 : batch5.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint5
theorem Row5.block5 : batch5.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint5
theorem Row6.block5 : batch5.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint5
theorem Row7.block5 : batch5.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint5
theorem Row8.block5 : batch5.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint5
end Myers.Sampling
