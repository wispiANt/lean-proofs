module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c110 : joint chunk110 := by decide +kernel
private theorem c111 : joint chunk111 := by decide +kernel
private theorem c112 : joint chunk112 := by decide +kernel
private theorem c113 : joint chunk113 := by decide +kernel
private theorem c114 : joint chunk114 := by decide +kernel
private theorem c115 : joint chunk115 := by decide +kernel
private theorem c116 : joint chunk116 := by decide +kernel
private theorem c117 : joint chunk117 := by decide +kernel
private theorem c118 : joint chunk118 := by decide +kernel
private theorem c119 : joint chunk119 := by decide +kernel
theorem joint11 : batch11.all joint := by
  simp only [batch11, List.all_cons, List.all_nil, Bool.and_true, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119]
theorem Row1.block11 : batch11.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint11
theorem Row2.block11 : batch11.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint11
theorem Row4.block11 : batch11.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint11
theorem Row5.block11 : batch11.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint11
theorem Row6.block11 : batch11.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint11
theorem Row7.block11 : batch11.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint11
theorem Row8.block11 : batch11.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint11
end Myers.Sampling
