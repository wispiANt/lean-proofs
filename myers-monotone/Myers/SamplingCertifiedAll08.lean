module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c080 : joint chunk080 := by decide +kernel
private theorem c081 : joint chunk081 := by decide +kernel
private theorem c082 : joint chunk082 := by decide +kernel
private theorem c083 : joint chunk083 := by decide +kernel
private theorem c084 : joint chunk084 := by decide +kernel
private theorem c085 : joint chunk085 := by decide +kernel
private theorem c086 : joint chunk086 := by decide +kernel
private theorem c087 : joint chunk087 := by decide +kernel
private theorem c088 : joint chunk088 := by decide +kernel
private theorem c089 : joint chunk089 := by decide +kernel
theorem joint8 : batch8.all joint := by
  simp only [batch8, List.all_cons, List.all_nil, Bool.and_true, c080, c081, c082, c083, c084, c085, c086, c087, c088, c089]
theorem Row1.block8 : batch8.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint8
theorem Row2.block8 : batch8.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint8
theorem Row4.block8 : batch8.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint8
theorem Row5.block8 : batch8.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint8
theorem Row6.block8 : batch8.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint8
theorem Row7.block8 : batch8.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint8
theorem Row8.block8 : batch8.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint8
end Myers.Sampling
