module

public import FixedProof.SystemsDef
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Nonlinear
open Set intervalIntegral MeasureTheory
noncomputable section

private theorem continuous_speed :
    Continuous (fun u : ℝ => Real.smoothTransition ((4 - u ^ 2) / 3)) :=
  Real.smoothTransition.continuous.comp (by fun_prop)

theorem saturation_derivative (t : ℝ) :
    HasDerivAt saturation (Real.smoothTransition ((4 - t ^ 2) / 3)) t :=
  integral_hasDerivAt_right (continuous_speed.intervalIntegrable _ _)
    continuous_speed.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_speed.continuousAt

theorem saturation_mono : Monotone saturation :=
  monotone_of_deriv_nonneg (fun x => (saturation_derivative x).differentiableAt)
    (fun x => by rw [(saturation_derivative x).deriv]; exact Real.smoothTransition.nonneg _)

theorem saturation_local {t : ℝ} (ht : |t| ≤ 1) : saturation t = t := by
  unfold saturation
  have hu (u : ℝ) (hm : u ∈ uIcc 0 t) : |u| ≤ 1 := by
    rw [mem_uIcc] at hm
    rw [abs_le] at ht ⊢
    rcases hm with h | h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  calc
    _ = ∫ u in (0 : ℝ)..t, (1 : ℝ) := integral_congr fun u hm =>
      Real.smoothTransition.one_of_one_le (by nlinarith [hu u hm, sq_abs u, abs_nonneg u])
    _ = t := by simp


private theorem speed_tail (a b : ℝ) (h : (2 ≤ a ∧ 2 ≤ b) ∨ (a ≤ -2 ∧ b ≤ -2)) :
    (∫ u in a..b, Real.smoothTransition ((4 - u ^ 2) / 3)) = 0 := by
  have H (u : ℝ) (hu : u ∈ uIcc a b) :
      Real.smoothTransition ((4 - u ^ 2) / 3) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [mem_uIcc] at hu
    rcases h with h | h <;> rcases hu with hu | hu <;>
      nlinarith [h.1, h.2, hu.1, hu.2]
  rw [integral_congr H, intervalIntegral.integral_zero]

theorem saturation_upper_tail {t : ℝ} (ht : 2 ≤ t) : saturation t = saturation 2 := by
  have h := integral_add_adjacent_intervals (μ := volume)
    (continuous_speed.intervalIntegrable 0 2) (continuous_speed.intervalIntegrable 2 t)
  change saturation 2 + _ = saturation t at h
  rw [speed_tail _ _ (Or.inl ⟨le_rfl, ht⟩), add_zero] at h
  exact h.symm

theorem saturation_lower_tail {t : ℝ} (ht : t ≤ -2) : saturation t = saturation (-2) := by
  have h := integral_add_adjacent_intervals (μ := volume)
    (continuous_speed.intervalIntegrable 0 (-2)) (continuous_speed.intervalIntegrable (-2) t)
  change saturation (-2) + _ = saturation t at h
  rw [speed_tail _ _ (Or.inr ⟨le_rfl, ht⟩), add_zero] at h
  exact h.symm

theorem saturation_bound (t : ℝ) : |saturation t| ≤ 2 := by
  have upper (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2) : saturation z ≤ 2 := by
    unfold saturation
    have h := integral_mono_on (μ := volume) hz (continuous_speed.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => Real.smoothTransition.le_one _)
    exact (by simpa using h : _ ≤ z).trans hz'
  have lower (z : ℝ) (hz : z ≤ 0) (hz' : -2 ≤ z) : -2 ≤ saturation z := by
    unfold saturation
    rw [integral_symm]
    have h := integral_mono_on (μ := volume) hz (continuous_speed.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => Real.smoothTransition.le_one _)
    simp only [intervalIntegral.integral_const, sub_zero, zero_sub, smul_eq_mul, mul_one] at h
    linarith
  have zero : saturation 0 = 0 := by simp [saturation]
  apply abs_le.mpr
  constructor
  · rcases le_total 0 t with ht | ht
    · exact (by rw [zero]; norm_num : -2 ≤ saturation 0).trans (saturation_mono ht)
    · rcases le_total (-2) t with h | h
      · exact lower t ht h
      · rw [saturation_lower_tail h]
        exact lower _ (by norm_num) le_rfl
  · rcases le_total t 0 with ht | ht
    · exact (saturation_mono ht).trans (by rw [zero]; norm_num)
    · rcases le_total t 2 with h | h
      · exact upper t ht h
      · rw [saturation_upper_tail h]
        exact upper _ (by norm_num) le_rfl

private theorem continuous_penalty_integrand (C₀ x : ℝ) :
    Continuous (fun u => Real.exp (slope C₀ x * saturation u) - 1) := by
  have h : Differentiable ℝ saturation := fun u => (saturation_derivative u).differentiableAt
  have := h.continuous
  fun_prop

theorem penalty_derivative (C₀ x t : ℝ) :
    HasDerivAt (penalty C₀ x) (Real.exp (slope C₀ x * saturation t) - 1) t :=
  integral_hasDerivAt_right ((continuous_penalty_integrand C₀ x).intervalIntegrable _ _)
    (continuous_penalty_integrand C₀ x).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_penalty_integrand C₀ x).continuousAt

theorem slope_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (x : ℝ) : 0 ≤ slope C₀ x := by
  unfold slope
  positivity

theorem penalty_convex {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (x : ℝ) :
    ConvexOn ℝ univ (penalty C₀ x) := by
  have diff : Differentiable ℝ (penalty C₀ x) :=
    fun t => (penalty_derivative C₀ x t).differentiableAt
  apply MonotoneOn.convexOn_of_deriv convex_univ diff.continuous.continuousOn
    diff.differentiableOn
  intro a _ b _ hab
  simp only [(penalty_derivative C₀ x _).deriv]
  exact sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (saturation_mono hab) (slope_nonneg hC₀ x))) _

theorem add_penalty_mono (C₀ x : ℝ) : Monotone fun t => t + penalty C₀ x t := by
  have h (t : ℝ) : HasDerivAt (fun u => u + penalty C₀ x u)
      (Real.exp (slope C₀ x * saturation t)) t := by
    convert (hasDerivAt_id t).add (penalty_derivative C₀ x t) using 1
    · rfl
    · ring
  exact monotone_of_deriv_nonneg (fun t => (h t).differentiableAt)
    (fun t => by rw [(h t).deriv]; positivity)

theorem penalty_eq_unsaturated {C₀ x t : ℝ} (ht : |t| ≤ 1) :
    penalty C₀ x t = ∫ u in (0 : ℝ)..t, Real.exp (slope C₀ x * u) - 1 := by
  refine integral_congr fun u hu => ?_
  rw [saturation_local]
  rw [mem_uIcc] at hu
  rw [abs_le] at ht ⊢
  rcases hu with h | h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

theorem penalty_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (x t : ℝ) : 0 ≤ penalty C₀ x t := by
  have zero : saturation 0 = 0 := by simp [saturation]
  unfold penalty
  rcases le_total 0 t with ht | ht
  · exact integral_nonneg ht fun u hu => sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (mul_nonneg (slope_nonneg hC₀ x) (zero ▸ saturation_mono hu.1)))
  · rw [integral_symm, ← intervalIntegral.integral_neg]
    exact integral_nonneg ht fun u hu => neg_nonneg.mpr (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (slope_nonneg hC₀ x) (zero ▸ saturation_mono hu.2))))

theorem abs_saturation_le (t : ℝ) : |saturation t| ≤ |t| := by
  unfold saturation
  simpa only [Real.norm_eq_abs, sub_zero, one_mul] using
    (norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
      (f := fun u => Real.smoothTransition ((4 - u ^ 2) / 3)) fun u _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _)

theorem continuous_penalty (C₀ : ℝ) : Continuous (fun p : ℝ × ℝ => penalty C₀ p.1 p.2) := by
  have hs : Continuous saturation :=
    Differentiable.continuous (fun t => (saturation_derivative t).differentiableAt)
  have hA : Continuous (slope C₀) := by unfold slope; fun_prop
  let f : (ℝ × ℝ) → ℝ → ℝ := fun p u =>
    Real.exp (slope C₀ p.1 * saturation (p.2 * u)) - 1
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := volume) hf
    (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ)))
  have eq (p : ℝ × ℝ) : penalty C₀ p.1 p.2 = p.2 * ∫ u in Icc (0 : ℝ) 1, f p u := by
    unfold penalty
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have eq := smul_integral_comp_mul_left
      (fun u => Real.exp (slope C₀ p.1 * saturation u) - 1) p.2 (a := 0) (b := 1)
    simpa [f, smul_eq_mul] using eq.symm
  simp_rw [eq]
  exact continuous_snd.mul h

private theorem exp_sub_one_abs (v : ℝ) :
    |Real.exp v - 1| ≤ |v| * Real.exp |v| := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hv))]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith only [h]
  · rw [abs_of_nonpos hv, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hv))]
    have h := Real.add_one_le_exp v
    have e := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hv)
    nlinarith only [h, mul_le_mul_of_nonneg_left e (neg_nonneg.mpr hv)]

theorem penalty_quadratic {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (x t : ℝ) :
    penalty C₀ x t ≤ Real.exp (3 * C₀) * Real.exp (3 * C₀ * |x|) * t ^ 2 := by
  let A := slope C₀ x
  have A0 : 0 ≤ A := slope_nonneg hC₀ x
  have bound : |penalty C₀ x t| ≤ (A * Real.exp (2 * A) * |t|) * |t| := by
    unfold penalty
    rw [← Real.norm_eq_abs]
    change ‖∫ u in (0 : ℝ)..t, Real.exp (A * saturation u) - 1‖ ≤ _
    refine (norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := A * Real.exp (2 * A) * |t|) ?_).trans_eq ?_
    · intro u hu
      have hut : |u| ≤ |t| := by
        rw [uIoc, mem_Ioc] at hu
        rcases le_total (0 : ℝ) t with ht | ht
        · rw [min_eq_left ht, max_eq_right ht] at hu
          rw [abs_of_nonneg hu.1.le, abs_of_nonneg ht]
          exact hu.2
        · rw [min_eq_right ht, max_eq_left ht] at hu
          rw [abs_of_nonpos hu.2, abs_of_nonpos ht]
          linarith [hu.1]
      rw [Real.norm_eq_abs]
      apply (exp_sub_one_abs _).trans
      rw [abs_mul, abs_of_nonneg A0]
      have h1 := (abs_saturation_le u).trans hut
      have h2 := saturation_bound u
      calc
        _ ≤ (A * |t|) * Real.exp (A * 2) := by gcongr
        _ = _ := by ring_nf
    · rw [sub_zero]
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩
  have hA : A ≤ C₀ * (1 + |x|) := mul_le_mul_of_nonneg_left hs hC₀
  have hExp : A * Real.exp (2 * A) ≤ Real.exp (3 * C₀) * Real.exp (3 * C₀ * |x|) := by
    calc
      _ ≤ Real.exp A * Real.exp (2 * A) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp A]) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (A * Real.exp (2 * A) * |t|) * |t| := (le_abs_self _).trans bound
    _ = A * Real.exp (2 * A) * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hExp (sq_nonneg _)

end
end Nonlinear
