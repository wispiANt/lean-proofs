module

public import Joined.Location.RegressionConvergence

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- In the homogeneous window the exact slice variance factor is
asymptotic to the reciprocal sampling ratio. -/
theorem homogeneous_variance_factor_limit {r d : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop) :
    Tendsto (fun i => (r i:ℝ)*vfac (univ : Row (r i*d i)) (d i)) atTop (𝓝 1) := by
  let J i := (1:ℝ)/(r i:ℝ)
  let B i := (1:ℝ)/((r i*d i:ℕ):ℝ)
  have hr' : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hJ : Tendsto J atTop (𝓝 0) := by
    simpa only [J,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hr'
  have hB : Tendsto B atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hJ
      (.of_forall fun _ => by unfold B; positivity) ?_
    filter_upwards [hr.eventually_gt_atTop 0,hd.eventually_gt_atTop 0] with i hri hdi
    have hN := Nat.le_mul_of_pos_right (r i) hdi
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hri) (by exact_mod_cast hN)
  have hEq : (fun i => (r i:ℝ)*vfac (univ : Row (r i*d i)) (d i)) =ᶠ[atTop]
      (fun i => (1-J i)/(1-B i)) := by
    filter_upwards [hr.eventually_ge_atTop 2,hd.eventually_gt_atTop 0] with i hri hdi
    have hrp : (0:ℝ) < r i := by exact_mod_cast (show 0 < r i by omega)
    have hdp : (0:ℝ) < d i := by exact_mod_cast hdi
    have hN : (1:ℝ) < (r i:ℝ)*d i := by
      have hn : 1 < r i*d i := lt_of_lt_of_le (by omega : 1 < r i) (Nat.le_mul_of_pos_right _ hdi)
      exact_mod_cast hn
    have hJ' : (r i:ℝ) ≠ 0 := hrp.ne'
    have hB' : (r i:ℝ)*d i-1 ≠ 0 := (sub_pos.mpr hN).ne'
    have hB₀ : (r i:ℝ)*d i ≠ 0 := (mul_pos hrp hdp).ne'
    have hB₁ : 1-(1/((r i:ℝ)*d i)) ≠ 0 := by
      exact (sub_pos.mpr ((div_lt_one (mul_pos hrp hdp)).mpr hN)).ne'
    simp only [vfac,card_univ,Fintype.card_fin,J,B,Nat.cast_mul]
    field_simp
  refine Tendsto.congr' hEq.symm ?_
  simpa only [sub_zero,div_one,Pi.div_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub hJ).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub hB) (by norm_num : 1-0 ≠ (0:ℝ))

end Window.Location
