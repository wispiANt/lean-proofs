module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c220 : joint chunk220 := by decide +kernel
private theorem c221 : joint chunk221 := by decide +kernel
private theorem c222 : joint chunk222 := by decide +kernel
private theorem c223 : joint chunk223 := by decide +kernel
private theorem c224 : joint chunk224 := by decide +kernel
private theorem c225 : joint chunk225 := by decide +kernel
private theorem c226 : joint chunk226 := by decide +kernel
private theorem c227 : joint chunk227 := by decide +kernel
private theorem c228 : joint chunk228 := by decide +kernel
private theorem c229 : joint chunk229 := by decide +kernel
theorem joint22 : batch22.all joint := by
  simp only [batch22, List.all_cons, List.all_nil, Bool.and_true, c220, c221, c222, c223, c224, c225, c226, c227, c228, c229]
theorem Row1.block22 : batch22.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint22
theorem Row2.block22 : batch22.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint22
theorem Row4.block22 : batch22.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint22
theorem Row5.block22 : batch22.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint22
theorem Row6.block22 : batch22.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint22
theorem Row7.block22 : batch22.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint22
theorem Row8.block22 : batch22.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint22
end Myers.Sampling
