module

public import Myers.SamplingJoint

@[expose] public section

namespace Myers.Sampling
open Grouped
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem c180 : joint chunk180 := by decide +kernel
private theorem c181 : joint chunk181 := by decide +kernel
private theorem c182 : joint chunk182 := by decide +kernel
private theorem c183 : joint chunk183 := by decide +kernel
private theorem c184 : joint chunk184 := by decide +kernel
private theorem c185 : joint chunk185 := by decide +kernel
private theorem c186 : joint chunk186 := by decide +kernel
private theorem c187 : joint chunk187 := by decide +kernel
private theorem c188 : joint chunk188 := by decide +kernel
private theorem c189 : joint chunk189 := by decide +kernel
theorem joint18 : batch18.all joint := by
  simp only [batch18, List.all_cons, List.all_nil, Bool.and_true, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189]
theorem Row1.block18 : batch18.all (fun l => l.all (check Row1.row)) := Row1.from_joint joint18
theorem Row2.block18 : batch18.all (fun l => l.all (check Row2.row)) := Row2.from_joint joint18
theorem Row4.block18 : batch18.all (fun l => l.all (check Row4.row)) := Row4.from_joint joint18
theorem Row5.block18 : batch18.all (fun l => l.all (check Row5.row)) := Row5.from_joint joint18
theorem Row6.block18 : batch18.all (fun l => l.all (check Row6.row)) := Row6.from_joint joint18
theorem Row7.block18 : batch18.all (fun l => l.all (check Row7.row)) := Row7.from_joint joint18
theorem Row8.block18 : batch18.all (fun l => l.all (check Row8.row)) := Row8.from_joint joint18
end Myers.Sampling
