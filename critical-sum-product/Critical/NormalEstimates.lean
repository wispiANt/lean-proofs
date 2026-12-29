module
public import Critical.Threshold
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real ProbabilityTheory Filter Topology
namespace Critical

theorem phi_formula (x : ℝ) : φ x = (√(2*π))⁻¹ * exp (-x^2/2) := by
  simp [φ,gaussianPDFReal_def]

theorem Phi_symm (x : ℝ) : Φ x + Φ (-x) = 1 := by
  let f := fun t => Φ t + Φ (-t)
  have h (t) : HasDerivAt f 0 t := by
    convert (Phi_deriv t).add ((Phi_deriv (-t)).comp t (hasDerivAt_id' t).neg) using 1 <;> try rfl
    simp [phi_formula]
  have c := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv)
  have l : Tendsto f atTop (𝓝 1) := by
    have a : Tendsto Φ atTop (𝓝 1) := tendsto_cdf_atTop _
    have b : Tendsto Φ atBot (𝓝 0) := tendsto_cdf_atBot _
    simpa only [f,Function.comp_def,add_zero] using a.add (b.comp tendsto_neg_atTop_atBot)
  exact tendsto_nhds_unique (tendsto_const_nhds (x := f x))
    (l.congr' (Eventually.of_forall fun y => c y x))

theorem Phi_half : Φ 0 = 1/2 := by
  have h := Phi_symm 0
  rw [neg_zero] at h
  linarith

theorem phi_max (x : ℝ) : φ x ≤ φ 0 := by
  rw [phi_formula,phi_formula]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg x])) (by positivity)

theorem mills_lower (x : ℝ) : Φ x + φ x * x / (1+x^2) ≤ 1 := by
  let f := fun y : ℝ => Φ y + φ y * y / (1+y^2)
  have h (y : ℝ) : HasDerivAt f (2*φ y / (1+y^2)^2) y := by
    convert (Phi_deriv y).add (((phi_deriv y).mul (hasDerivAt_id' y)).div
      (((hasDerivAt_id' y).pow 2).const_add 1) (by change 1+y^2 ≠ 0; positivity)) using 1
    simp only [Pi.mul_apply,Pi.pow_apply]
    field_simp
    ring
  have m : StrictMono f := strictMono_of_deriv_pos fun y => by
    rw [(h y).deriv]
    have := phi_pos y
    positivity
  have a := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := φ 0)).div_atTop (show Tendsto (fun y : ℝ => y) atTop atTop from tendsto_id))
  rw [add_zero] at a
  apply ge_of_tendsto a
  filter_upwards [eventually_gt_atTop x,eventually_gt_atTop 0] with y hy yp
  apply le_trans (m hy).le
  apply add_le_add (Phi_mem y).2.le
  rw [div_le_div_iff₀ (by positivity) yp]
  linarith only [mul_le_mul_of_nonneg_right (phi_max y) (sq_nonneg y),phi_pos 0]

theorem phi_scale : (39:ℝ)/100 < (√(2*π))⁻¹ := by
  rw [← one_div,lt_div_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ 2*π),pi_lt_d2]

theorem phi_local {x : ℝ} (h : |x| ≤ 2/5) : 9/25 < φ x := by
  have w := abs_le.mp h
  have b : 23/25 ≤ exp (-x^2/2) := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith [w.1,w.2]
  have a : (392:ℝ)/1000 < (√(2*π))⁻¹ := by
    rw [← one_div,lt_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ 2*π),pi_lt_d2]
  rw [phi_formula]
  nlinarith [mul_lt_mul_of_pos_right a (show (0:ℝ)<23/25 by norm_num),
    mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (√(2*π))⁻¹)]

theorem Phi_gap {x y : ℝ} (hx : -(2/5) ≤ x) (hy : y ≤ 2/5) (l : x ≤ y) :
    (9/25)*(y-x) ≤ Φ y - Φ x := by
  rcases l.eq_or_lt with e|e
  · simp [e]
  obtain ⟨z,h,g⟩ := exists_hasDerivAt_eq_slope Φ φ e Phi_cont.continuousOn (fun t _ => Phi_deriv t)
  have a := phi_local (x := z) (abs_le.mpr ⟨hx.trans h.1.le,h.2.le.trans hy⟩)
  exact (le_div_iff₀ (sub_pos.mpr e)).mp (a.le.trans_eq g)

theorem Phi_low : Φ (-(2/5)) < 3/8 := by
  linarith [Phi_half,Phi_gap (x := -(2/5)) (y := 0) le_rfl (by norm_num) (by norm_num)]

theorem Phi_high : Φ (7/5) < 15/16 := by
  have a : 7/50 < φ (7/5) := by
    rw [phi_formula]
    have b := exp_neg_one_gt_d9.trans (exp_lt_exp.mpr (by norm_num : (-1:ℝ) < -(7/5)^2/2))
    exact lt_trans (by norm_num) (mul_lt_mul phi_scale b.le (by norm_num) (by positivity))
  have h := mills_lower (7/5)
  norm_num at h
  linarith
end Critical
