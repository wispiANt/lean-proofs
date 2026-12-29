module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c070 : joint chunk070 := by decide +kernel
private theorem c071 : joint chunk071 := by decide +kernel
private theorem c072 : joint chunk072 := by decide +kernel
private theorem c073 : joint chunk073 := by decide +kernel
private theorem c074 : joint chunk074 := by decide +kernel
private theorem c075 : joint chunk075 := by decide +kernel
private theorem c076 : joint chunk076 := by decide +kernel
private theorem c077 : joint chunk077 := by decide +kernel
private theorem c078 : joint chunk078 := by decide +kernel
private theorem c079 : joint chunk079 := by decide +kernel
theorem joint7 : batch7.all joint := by
  simp only [batch7, List.all_cons, List.all_nil, Bool.and_true, c070, c071, c072, c073, c074, c075, c076, c077, c078, c079]
theorem Row1.block7 : batch7.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint7
theorem Row2.block7 : batch7.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint7
theorem Row4.block7 : batch7.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint7
theorem Row5.block7 : batch7.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint7
theorem Row6.block7 : batch7.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint7
theorem Row7.block7 : batch7.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint7
theorem Row8.block7 : batch7.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint7
end Myers.Sampling
