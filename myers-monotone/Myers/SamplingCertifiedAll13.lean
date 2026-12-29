module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c130 : joint chunk130 := by decide +kernel
private theorem c131 : joint chunk131 := by decide +kernel
private theorem c132 : joint chunk132 := by decide +kernel
private theorem c133 : joint chunk133 := by decide +kernel
private theorem c134 : joint chunk134 := by decide +kernel
private theorem c135 : joint chunk135 := by decide +kernel
private theorem c136 : joint chunk136 := by decide +kernel
private theorem c137 : joint chunk137 := by decide +kernel
private theorem c138 : joint chunk138 := by decide +kernel
private theorem c139 : joint chunk139 := by decide +kernel
theorem joint13 : batch13.all joint := by
  simp only [batch13, List.all_cons, List.all_nil, Bool.and_true, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139]
theorem Row1.block13 : batch13.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint13
theorem Row2.block13 : batch13.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint13
theorem Row4.block13 : batch13.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint13
theorem Row5.block13 : batch13.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint13
theorem Row6.block13 : batch13.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint13
theorem Row7.block13 : batch13.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint13
theorem Row8.block13 : batch13.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint13
end Myers.Sampling
