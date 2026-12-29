module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c210 : joint chunk210 := by decide +kernel
private theorem c211 : joint chunk211 := by decide +kernel
private theorem c212 : joint chunk212 := by decide +kernel
private theorem c213 : joint chunk213 := by decide +kernel
private theorem c214 : joint chunk214 := by decide +kernel
private theorem c215 : joint chunk215 := by decide +kernel
private theorem c216 : joint chunk216 := by decide +kernel
private theorem c217 : joint chunk217 := by decide +kernel
private theorem c218 : joint chunk218 := by decide +kernel
private theorem c219 : joint chunk219 := by decide +kernel
theorem joint21 : batch21.all joint := by
  simp only [batch21, List.all_cons, List.all_nil, Bool.and_true, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219]
theorem Row1.block21 : batch21.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint21
theorem Row2.block21 : batch21.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint21
theorem Row4.block21 : batch21.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint21
theorem Row5.block21 : batch21.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint21
theorem Row6.block21 : batch21.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint21
theorem Row7.block21 : batch21.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint21
theorem Row8.block21 : batch21.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint21
end Myers.Sampling
