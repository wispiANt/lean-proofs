module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c120 : joint chunk120 := by decide +kernel
private theorem c121 : joint chunk121 := by decide +kernel
private theorem c122 : joint chunk122 := by decide +kernel
private theorem c123 : joint chunk123 := by decide +kernel
private theorem c124 : joint chunk124 := by decide +kernel
private theorem c125 : joint chunk125 := by decide +kernel
private theorem c126 : joint chunk126 := by decide +kernel
private theorem c127 : joint chunk127 := by decide +kernel
private theorem c128 : joint chunk128 := by decide +kernel
private theorem c129 : joint chunk129 := by decide +kernel
theorem joint12 : batch12.all joint := by
  simp only [batch12, List.all_cons, List.all_nil, Bool.and_true, c120, c121, c122, c123, c124, c125, c126, c127, c128, c129]
theorem Row1.block12 : batch12.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint12
theorem Row2.block12 : batch12.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint12
theorem Row4.block12 : batch12.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint12
theorem Row5.block12 : batch12.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint12
theorem Row6.block12 : batch12.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint12
theorem Row7.block12 : batch12.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint12
theorem Row8.block12 : batch12.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint12
end Myers.Sampling
