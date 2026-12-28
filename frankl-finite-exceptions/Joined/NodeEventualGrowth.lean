module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_eventual_growth {ι : Type*} (f : Filter ι) (P : ι → ℝ)
    (hp : Tendsto P f atTop) (A B C : ℝ) (h : A < B) :
    (∀ᶠ i in f, C*P i^A ≤ P i^B) ∧
    (∀ᶠ i in f, C*Real.log (P i)*P i^A ≤ P i^B) := by
  have h₁ : 0 < B-A := sub_pos.mpr h
  have h₂ := (tendsto_rpow_atTop h₁).comp hp
  have h₃ := (isLittleO_log_rpow_atTop h₁).tendsto_div_nhds_zero.comp hp
  have h₄ : Tendsto (fun i => C*Real.log (P i)/(P i)^(B-A)) f (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,mul_div_assoc] using h₃.const_mul C
  rw [← eventually_and]
  filter_upwards [hp.eventually (eventually_gt_atTop 0),h₂.eventually (eventually_ge_atTop C),
    h₄.eventually (gt_mem_nhds zero_lt_one)] with i hi hc hl
  change C ≤ P i^(B-A) at hc
  change C*Real.log (P i)/P i^(B-A) < 1 at hl
  have hl' := (div_lt_one (by positivity : 0 < P i^(B-A))).mp hl
  rw [Real.rpow_sub hi] at hc hl'
  exact ⟨(le_div_iff₀ (by positivity)).mp hc,(le_div_iff₀ (by positivity)).mp hl'.le⟩

end Window.Pairs
