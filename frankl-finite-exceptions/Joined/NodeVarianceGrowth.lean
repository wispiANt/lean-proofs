module

public import Joined.NodeEventualGrowth

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_variance_growth {ι : Type*} (f : Filter ι) (P S : ι → ℝ)
    (A B : ℝ) (hB : 0 < B) (hp : Tendsto P f atTop)
    (hs : Tendsto (fun i => S i/P i) f (𝓝 0)) :
    ∀ᶠ i in f, A*S i^2 ≤ B*P i^2 ∧ A*Real.log (P i) ≤ B*P i^2 := by
  have h₁ : Tendsto (fun i => A*(S i/P i)^2) f (𝓝 0) := by simpa using (hs.pow 2).const_mul A
  filter_upwards [hp.eventually (eventually_gt_atTop 0),h₁.eventually (gt_mem_nhds hB),
    (node_eventual_growth f P hp 0 2 (A/B) (by norm_num)).2] with i hi h₂ h₃
  change A*(S i/P i)^2 < B at h₂
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at h₂
  rw [Real.rpow_zero,mul_one,Real.rpow_two,div_mul_eq_mul_div,div_le_iff₀ hB] at h₃
  exact ⟨h₂.le,by linarith⟩

end Window.Pairs
