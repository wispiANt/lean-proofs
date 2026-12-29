module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c190 : joint chunk190 := by decide +kernel
private theorem c191 : joint chunk191 := by decide +kernel
private theorem c192 : joint chunk192 := by decide +kernel
private theorem c193 : joint chunk193 := by decide +kernel
private theorem c194 : joint chunk194 := by decide +kernel
private theorem c195 : joint chunk195 := by decide +kernel
private theorem c196 : joint chunk196 := by decide +kernel
private theorem c197 : joint chunk197 := by decide +kernel
private theorem c198 : joint chunk198 := by decide +kernel
private theorem c199 : joint chunk199 := by decide +kernel
theorem joint19 : batch19.all joint := by
  simp only [batch19, List.all_cons, List.all_nil, Bool.and_true, c190, c191, c192, c193, c194, c195, c196, c197, c198, c199]
theorem Row1.block19 : batch19.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint19
theorem Row2.block19 : batch19.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint19
theorem Row4.block19 : batch19.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint19
theorem Row5.block19 : batch19.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint19
theorem Row6.block19 : batch19.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint19
theorem Row7.block19 : batch19.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint19
theorem Row8.block19 : batch19.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint19
end Myers.Sampling
