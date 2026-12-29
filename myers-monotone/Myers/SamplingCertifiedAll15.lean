module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c150 : joint chunk150 := by decide +kernel
private theorem c151 : joint chunk151 := by decide +kernel
private theorem c152 : joint chunk152 := by decide +kernel
private theorem c153 : joint chunk153 := by decide +kernel
private theorem c154 : joint chunk154 := by decide +kernel
private theorem c155 : joint chunk155 := by decide +kernel
private theorem c156 : joint chunk156 := by decide +kernel
private theorem c157 : joint chunk157 := by decide +kernel
private theorem c158 : joint chunk158 := by decide +kernel
private theorem c159 : joint chunk159 := by decide +kernel
theorem joint15 : batch15.all joint := by
  simp only [batch15, List.all_cons, List.all_nil, Bool.and_true, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159]
theorem Row1.block15 : batch15.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint15
theorem Row2.block15 : batch15.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint15
theorem Row4.block15 : batch15.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint15
theorem Row5.block15 : batch15.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint15
theorem Row6.block15 : batch15.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint15
theorem Row7.block15 : batch15.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint15
theorem Row8.block15 : batch15.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint15
end Myers.Sampling
