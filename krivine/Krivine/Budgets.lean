module
public import Krivine.MixTailDefs

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries

theorem convergence_of_geometric {c : PowerSeries ℝ} {m r : ℝ} (hm : 1 < m)
    (hr : 0 < r)
    (hb : ∀ n : ℕ, |coeff (n+1) c| ≤ r * Real.cosh r / ((n:ℝ)+1) * (1/m)^(n+1)) :
    AtOne c := by
  have hp : 0 < m := zero_lt_one.trans hm
  have hq : 0 < 1/m := by positivity
  have hs := summable_geometric_of_lt_one hq.le ((div_lt_one hp).mpr hm)
  apply Summable.of_nonneg_of_le (term_nonneg zero_le_one) _
    (hs.mul_left (r * Real.cosh r * (1/m)))
  intro n
  rw [term, one_pow, mul_one]
  refine (hb n).trans ?_
  rw [pow_succ', ← mul_assoc]
  have hc := Real.cosh_pos r
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by simp)) hq.le)
    (by positivity)

variable {x y : ℝ} {c : PowerSeries ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
  (hy : y ∈ Set.Icc (0:ℝ) 1) (hc : Inverts x y c)

include hx hy hc in
theorem at_one (ht : 0 < x*y) : AtOne c := by
  obtain ⟨r,hr,hr',hm⟩ := Disk.exists_radius ht
  exact convergence_of_geometric hm hr
    (exact_direct hx hy hc hr hr' (zero_lt_one.trans hm) le_rfl)

theorem sine_norm (n : ℕ) :
    ‖coeff (2*n+1) (jet Complex.sin)‖ = 1 / ((2*n+1).factorial : ℝ) := by
  simp [jet, coeff_mk, norm_pow]

include hx hy hc in
theorem long_budget : Mix.longBudget x y c := by
  intro n hn
  have hu : x*y ≤ 1 := (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul _)
  have ht := mul_nonneg hx.1 hy.1
  have hr : (0:ℝ) < 29/20 := by norm_num
  rw [Mix.B]
  split
  · next hs =>
    have hm : 992/1000 ≤ base (x*y) (29/20) := by
      have ha := Disk.sin_lb
      have hpos : 0 ≤ Real.sin (29/20) := by linarith
      exact ha.le.trans (le_add_of_nonneg_right (by positivity))
    refine (exact_direct hx hy hc hr Disk.radius_lt (by norm_num) hm (2*n)).trans ?_
    apply le_add_of_nonneg_of_le (by positivity)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hden : (41:ℝ) ≤ ↑(2*n) + (1:ℝ) := by exact_mod_cast (by omega : 41 ≤ 2*n+1)
    have hcos := Real.cosh_pos (29/20)
    calc
      _ ≤ (29/20) * (23/10) / (41:ℝ) :=
        div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left Disk.cosh_ub.le hr.le) (by norm_num) hden
      _ ≤ _ := by linarith
  · next hs =>
    have hd := exact_diff hx hy hc hr Disk.radius_lt (by norm_num)
      (Disk.denom_lb (le_of_not_gt hs)) (by norm_num) (Disk.diff_ub hu) (2*n)
    have hnorm := norm_le_norm_sub_add ((coeff (2*n+1) c : ℝ):ℂ)
      (coeff (2*n+1) (jet Complex.sin))
    rw [Complex.norm_real, Real.norm_eq_abs, sine_norm] at hnorm
    refine hnorm.trans ?_
    rw [add_comm]
    apply add_le_add le_rfl
    refine hd.trans ?_
    rw [show 2*n+2 = 2*n+1+1 by omega, pow_succ', ← mul_assoc (1-x*y), ← mul_assoc _ (1/(1138/1000))]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1 := mul_le_mul_of_nonneg_right Disk.cosh_ub.le (sub_nonneg.mpr hu)
    linarith

end Krivine
