module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c020 : joint chunk020 := by decide +kernel
private theorem c021 : joint chunk021 := by decide +kernel
private theorem c022 : joint chunk022 := by decide +kernel
private theorem c023 : joint chunk023 := by decide +kernel
private theorem c024 : joint chunk024 := by decide +kernel
private theorem c025 : joint chunk025 := by decide +kernel
private theorem c026 : joint chunk026 := by decide +kernel
private theorem c027 : joint chunk027 := by decide +kernel
private theorem c028 : joint chunk028 := by decide +kernel
private theorem c029 : joint chunk029 := by decide +kernel
theorem joint2 : batch2.all joint := by
  simp only [batch2, List.all_cons, List.all_nil, Bool.and_true, c020, c021, c022, c023, c024, c025, c026, c027, c028, c029]
theorem Row1.block2 : batch2.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint2
theorem Row2.block2 : batch2.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint2
theorem Row4.block2 : batch2.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint2
theorem Row5.block2 : batch2.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint2
theorem Row6.block2 : batch2.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint2
theorem Row7.block2 : batch2.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint2
theorem Row8.block2 : batch2.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint2
end Myers.Sampling
