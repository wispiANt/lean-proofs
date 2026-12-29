module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c170 : joint chunk170 := by decide +kernel
private theorem c171 : joint chunk171 := by decide +kernel
private theorem c172 : joint chunk172 := by decide +kernel
private theorem c173 : joint chunk173 := by decide +kernel
private theorem c174 : joint chunk174 := by decide +kernel
private theorem c175 : joint chunk175 := by decide +kernel
private theorem c176 : joint chunk176 := by decide +kernel
private theorem c177 : joint chunk177 := by decide +kernel
private theorem c178 : joint chunk178 := by decide +kernel
private theorem c179 : joint chunk179 := by decide +kernel
theorem joint17 : batch17.all joint := by
  simp only [batch17, List.all_cons, List.all_nil, Bool.and_true, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179]
theorem Row1.block17 : batch17.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint17
theorem Row2.block17 : batch17.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint17
theorem Row4.block17 : batch17.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint17
theorem Row5.block17 : batch17.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint17
theorem Row6.block17 : batch17.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint17
theorem Row7.block17 : batch17.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint17
theorem Row8.block17 : batch17.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint17
end Myers.Sampling
