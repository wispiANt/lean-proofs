module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c030 : joint chunk030 := by decide +kernel
private theorem c031 : joint chunk031 := by decide +kernel
private theorem c032 : joint chunk032 := by decide +kernel
private theorem c033 : joint chunk033 := by decide +kernel
private theorem c034 : joint chunk034 := by decide +kernel
private theorem c035 : joint chunk035 := by decide +kernel
private theorem c036 : joint chunk036 := by decide +kernel
private theorem c037 : joint chunk037 := by decide +kernel
private theorem c038 : joint chunk038 := by decide +kernel
private theorem c039 : joint chunk039 := by decide +kernel
theorem joint3 : batch3.all joint := by
  simp only [batch3, List.all_cons, List.all_nil, Bool.and_true, c030, c031, c032, c033, c034, c035, c036, c037, c038, c039]
theorem Row1.block3 : batch3.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint3
theorem Row2.block3 : batch3.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint3
theorem Row4.block3 : batch3.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint3
theorem Row5.block3 : batch3.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint3
theorem Row6.block3 : batch3.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint3
theorem Row7.block3 : batch3.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint3
theorem Row8.block3 : batch3.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint3
end Myers.Sampling
