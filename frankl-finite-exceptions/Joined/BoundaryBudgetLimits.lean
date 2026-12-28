module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Joined.BoundaryPoolCost
public import Joined.RankStatements

@[expose] public section

open Filter Window
open scoped Topology

namespace WindowRanks

theorem boundary_ratio_tends_zero (r b : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (r i : ℝ))) :
    Tendsto (fun i => ((b i : ℝ)+1)/(r i : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,hT⟩ := exists_nat_gt (max 1 (4/ε))
  filter_upwards [hb (ε/4) (by positivity), (tendsto_atTop.mp hr) T] with i HB HR
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  have hT' : (T : ℝ) ≤ r i := by exact_mod_cast HR
  have hR : 0 < (r i : ℝ) := lt_of_lt_of_le ((by norm_num : (0 : ℝ) < 1).trans_le
    ((le_max_left _ _).trans hT.le)) hT'
  have he : 4/ε < (r i : ℝ) := ((le_max_right _ _).trans_lt hT).trans_le hT'
  have hle : (b i : ℝ) ≤ ε/4*(r i : ℝ) := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using HB
  have hprod := (div_lt_iff₀ hε).mp he
  apply (div_lt_iff₀ hR).mpr
  linarith only [hle,hprod]

/-- If the moved interval is o(r), then the pool ratio diverges. -/
theorem boundary_pool_ratio_diverges (r b : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (r i : ℝ))) :
    Tendsto (fun i => boundaryPoolRatio (r i) (b i)) atTop atTop := by
  have hZ := boundary_ratio_tends_zero r b hr hb
  apply tendsto_atTop.mpr
  intro N
  have hp : 0 < (1 : ℝ)/(100*((N : ℝ)+1)) := by positivity
  filter_upwards [(tendsto_order.mp hZ).2 _ hp, (tendsto_atTop.mp hr) 1] with i H hri
  have hr' : (0 : ℝ) < r i := by exact_mod_cast hri
  have H' := (div_lt_iff₀ hr').mp H
  have H'' := (lt_div_iff₀ (show (0 : ℝ) < 100*((N : ℝ)+1) by positivity)).mp
    (show (b i : ℝ)+1 < (r i : ℝ)/(100*((N : ℝ)+1)) by
      simpa only [one_div,mul_comm (Inv.inv _),← div_eq_mul_inv] using H')
  have HH : N*(100*(b i+1)) ≤ r i := by
    have H₀ := mul_nonneg (show 0 ≤ (b i : ℝ)+1 by positivity) (show (0 : ℝ) ≤ 100 by norm_num)
    exact_mod_cast (show (N : ℝ)*(100*((b i : ℝ)+1)) ≤ r i by nlinarith only [H'',H₀])
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr HH

/-- A uniform entropy budget for the prescribed large-rank targets.
The limiting factor is the continuous function x·log(x) at zero. -/
theorem boundary_source_budget_small (r b : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (r i : ℝ)))
    (A η : ℝ) (hA : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ j : ℕ, 0 < j → j ≤ b i+1 →
      ∀ ell z : ℝ, 0 ≤ ell → ell ≤ 1 →
        z ≤ Real.log ((r i : ℝ)/((b i : ℝ)+1)) + 2*Real.log j + ell*j + A →
        (boundaryTargetCount (b i) j : ℝ)*(5*z) ≤ η*(r i : ℝ) := by
  let t i : ℝ := ((b i : ℝ)+1)/(r i : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := boundary_ratio_tends_zero r b hr hb
  have hCont : Continuous (fun t : ℝ => 15*(-(t*Real.log t)+(3+A)*t)) := by
    exact continuous_const.mul (Real.continuous_mul_log.neg.add (continuous_const.mul continuous_id))
  have hSmall := (tendsto_order.mp (show Tendsto
      (fun i => 15*(-(t i*Real.log (t i))+(3+A)*t i)) atTop (𝓝 0) from by
    simpa only [Function.comp_apply,Function.comp_def,mul_zero,zero_mul,zero_add,neg_zero] using (hCont.tendsto 0).comp ht)).2 η hη
  filter_upwards [hSmall, (tendsto_order.mp ht).2 1 (by norm_num), (tendsto_atTop.mp hr) 1]
    with i hSmall_i hTiny hRi
  intro j hj hjb ell z hell hell' hz
  let h := boundaryTargetCount (b i) j
  let W : ℝ := Real.log ((r i : ℝ)/((b i : ℝ)+1))
  have hr' : (0 : ℝ) < r i := by exact_mod_cast hRi
  have hden : (0 : ℝ) < (b i : ℝ)+1 := by positivity
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have ht' : 0 < t i := div_pos hden hr'
  have hW : 0 ≤ W := by
    have H : (r i : ℝ)/((b i : ℝ)+1) = (t i)⁻¹ := by simp [t]
    rw [show W = Real.log ((t i)⁻¹) from congrArg Real.log H]
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos ht'.le hTiny.le)
  obtain ⟨_,_,hJ,hH⟩ := boundary_target_count_bounds (b i) j hj hjb
  have hJ' : (h : ℝ)*j ≤ 3*((b i : ℝ)+1) := by exact_mod_cast hJ
  have hH' : (h : ℝ) ≤ 3*((b i : ℝ)+1) := by exact_mod_cast hH
  have hLogJ : Real.log j ≤ (j : ℝ) := Real.log_le_self hj'.le
  have H₀ := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) h)
  have H₁ := mul_le_mul_of_nonneg_left hLogJ (Nat.cast_nonneg (α := ℝ) h)
  have H₂ := mul_le_mul_of_nonneg_left hell' (show 0 ≤ (h : ℝ)*j by positivity)
  have H₃ := mul_le_mul_of_nonneg_right hH' (add_nonneg hW hA)
  have hBound : (h : ℝ)*(5*z) ≤ 15*((b i : ℝ)+1)*(W+3+A) := by
    nlinarith only [H₀,H₁,H₂,H₃,hJ']
  have hEq : 15*((b i : ℝ)+1)*(W+3+A)/(r i : ℝ) =
      15*(-(t i*Real.log (t i))+(3+A)*t i) := by
    have he : W = -Real.log (t i) := by rw [← Real.log_inv]; simp [W,t]
    rw [he]
    dsimp [t]
    ring
  have Hf := (div_lt_iff₀ hr').mp (hEq.trans_lt hSmall_i)
  exact hBound.trans Hf.le

end WindowRanks
