module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public section
open Filter Topology
namespace ExtentGap

theorem root_of_normalized {G : ℕ → ℝ} {C : ℝ}
    (bounds : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) - C * Real.sqrt n) ≤ G n)
    (hratio : Tendsto (fun n => G n / 2 ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => (G n) ^ (1 / (n : ℝ))) atTop (𝓝 2) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp hn
  have hl : Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 - C / Real.sqrt n)) atTop (𝓝 2) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hs.const_div_atTop C)
    simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    simpa [Function.comp_def, Real.exp_log (by norm_num : (0:ℝ) < 2)] using (Real.continuous_exp.tendsto _).comp (ht.const_mul (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [bounds, eventually_gt_atTop 0] with n h hn'
    have hp : 0 < (n : ℝ) := by positivity
    have he : 1 - C / Real.sqrt n = ((n : ℝ) - C * Real.sqrt n) * (1 / (n : ℝ)) := by
      rw [← mul_div_assoc, mul_one, sub_div, div_self hp.ne']
      congr 1
      rw [div_eq_div_iff (Real.sqrt_pos.mpr hp).ne' hp.ne', mul_assoc, ← sq,
        Real.sq_sqrt hp.le]
    rw [he, Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) h (by positivity)
  · filter_upwards [bounds, eventually_gt_atTop 0,
      hratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n h hn' hu'
    have hg : G n ≤ 2 ^ n := (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp
      (le_of_lt hu') |>.trans_eq (one_mul _)
    have hp : 0 < (n : ℝ) := by positivity
    apply (Real.rpow_le_rpow ((Real.rpow_nonneg (by norm_num) _).trans h) hg
      (by positivity : 0 ≤ 1 / (n : ℝ))).trans
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_one_div,
      div_self hp.ne', Real.rpow_one]

theorem limits_of_bounds {G : ℕ → ℝ} {C D : ℝ}
    (bounds : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((n : ℝ) - C * Real.sqrt n) ≤ G n ∧
      G n ≤ D * 2 ^ n / (n : ℝ)^2) :
    Tendsto (fun n => (G n) ^ (1 / (n : ℝ))) atTop (𝓝 2) ∧
    Tendsto (fun n => G n / 2 ^ n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => D / (n : ℝ)^2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn).const_div_atTop D
  have hratio : Tendsto (fun n => G n / 2 ^ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [bounds] with n h
      exact div_nonneg ((Real.rpow_nonneg (by norm_num) _).trans h.1) (by positivity)
    · filter_upwards [bounds] with n h
      rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div]
      exact h.2
  exact ⟨root_of_normalized (bounds.mono fun _ h => h.1) hratio, hratio⟩

end ExtentGap
