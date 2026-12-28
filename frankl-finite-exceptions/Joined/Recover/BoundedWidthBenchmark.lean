module

public import Joined.Recover.BoundedWidthZeroCount
public import Joined.Recover.LogWidthAsymptotics
public import Joined.Recover.StarSlice

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

theorem avoidance_probability_limit (n d m : ℕ → ℕ) {μ : ℝ}
    (hFit : ∀ᶠ i in atTop, 0 < n i ∧ 4*d i ≤ n i ∧ 4*m i ≤ n i)
    (hD : Tendsto (fun i => (d i : ℝ)/n i) atTop (𝓝 0))
    (hM : Tendsto (fun i => (m i : ℝ)/n i) atTop (𝓝 0))
    (hμ : Tendsto (fun i => (m i : ℝ)*d i/n i) atTop (𝓝 μ)) :
    Tendsto (fun i => ((n i-m i).choose (d i) : ℝ)/((n i).choose (d i))) atTop
      (𝓝 (Real.exp (-μ))) := by
  have hSmall := ((hμ.const_mul (8 : ℝ)).mul (hM.add hD))
  have hLower := hμ.neg.sub hSmall
  have hLower' : Tendsto
      (fun i => -((m i : ℝ)*d i/n i)-8*((m i : ℝ)*d i/n i)*((m i : ℝ)/n i+(d i : ℝ)/n i))
      atTop (𝓝 (-μ)) := by simpa only [zero_add,mul_zero,sub_zero] using hLower
  have hLog := tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower' hμ.neg
    (hFit.mono fun i h => (avoidance_ratio_log_bounds h.1 h.2.1 h.2.2).1)
    (hFit.mono fun i h => (avoidance_ratio_log_bounds h.1 h.2.1 h.2.2).2)
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp hLog
  refine hExp.congr' ?_
  filter_upwards [hFit] with i hi
  have h1 : d i ≤ n i-m i := by have := hi.2.1; have := hi.2.2; omega
  have h2 : d i ≤ n i := by omega
  exact Real.exp_log (div_pos (by exact_mod_cast Nat.choose_pos h1)
    (by exact_mod_cast Nat.choose_pos h2))


end Window.Recover
