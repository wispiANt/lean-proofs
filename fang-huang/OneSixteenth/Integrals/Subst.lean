module
public import OneSixteenth.Integrals.Mono

@[expose] public section

/-! Step 3: substitutions `w = sin x`, `y = √r w`, halving, and monotonicity of `H`. -/

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace FangHuang.SG.Int

lemma hh_cont {s : ℝ} (hs : 1 ≤ s) : Continuous (hh s) := by
  unfold hh
  exact (Real.continuous_sqrt.comp (by fun_prop)).mul
    (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith)))

noncomputable def HH (s : ℝ) : ℝ := ∫ y in (0:ℝ)..√s, hh s y

theorem HH_mono {m r : ℝ} (hm : 1 ≤ m) (hmr : m ≤ r) : HH m ≤ HH r := by
  have hr : 1 ≤ r := le_trans hm hmr
  have hsq : √m ≤ √r := Real.sqrt_le_sqrt hmr
  have hc := hh_cont hr
  unfold HH
  rw [← integral_add_adjacent_intervals (b := √m) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ y in (0:ℝ)..√m, hh m y ≤ ∫ y in (0:ℝ)..√m, hh r y := by
    apply integral_mono_on (Real.sqrt_nonneg _) ((hh_cont hm).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro y hy
    apply hh_mono hm hmr
    have : y ^ 2 ≤ √m ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have h2 : 0 ≤ ∫ y in √m..√r, hh r y := by
    apply integral_nonneg hsq
    intro y hy
    apply hh_nonneg r y (by linarith)
    have : y ^ 2 ≤ √r ^ 2 := pow_le_pow_left₀ ((Real.sqrt_nonneg _).trans hy.1) hy.2 2
    rwa [Real.sq_sqrt (by linarith)] at this
  linarith

noncomputable def kk (s w : ℝ) : ℝ := √(1 - w ^ 2) * (1 - 3/25 * w ^ 2) ^ (s - 1)

theorem subst_sin {s : ℝ} (hs : 1 ≤ s) :
    ∫ x in (0:ℝ)..π/2, Real.cos x ^ 2 * (1 - 3/25 * Real.sin x ^ 2) ^ (s - 1) =
      ∫ w in (0:ℝ)..1, kk s w := by
  have hk : Continuous (kk s) := by
    unfold kk
    exact (Real.continuous_sqrt.comp (by fun_prop)).mul
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith)))
  have := integral_comp_mul_deriv (a := 0) (b := π/2) (f := Real.sin) (f' := Real.cos)
    (fun x _ => Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn hk
  rw [Real.sin_zero, Real.sin_pi_div_two] at this
  rw [← this]
  apply integral_congr
  intro x hx
  rw [uIcc_of_le (by positivity)] at hx
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  simp only [Function.comp, kk]
  rw [show 1 - Real.sin x ^ 2 = Real.cos x ^ 2 by rw [← Real.cos_sq_add_sin_sq x]; ring,
    Real.sqrt_sq hc]
  ring

theorem subst_scale {s : ℝ} (hs : 1 ≤ s) :
    ∫ w in (0:ℝ)..1, kk s w = (1 / √s) * HH s := by
  have hq : 0 < √s := Real.sqrt_pos.mpr (by linarith)
  have := integral_comp_div (a := 0) (b := √s) (kk s) hq.ne'
  rw [zero_div, div_self hq.ne', smul_eq_mul] at this
  unfold HH
  rw [show (∫ y in (0:ℝ)..√s, hh s y) = ∫ y in (0:ℝ)..√s, kk s (y / √s) from ?_, this]
  · field_simp
  · apply integral_congr
    intro y _
    simp only [hh, kk]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    ring_nf

theorem halve (s : ℝ) :
    ∫ x in (0:ℝ)..π, Real.cos x ^ 2 * (1 - 3/25 * Real.sin x ^ 2) ^ (s - 1) =
      2 * ∫ x in (0:ℝ)..π/2, Real.cos x ^ 2 * (1 - 3/25 * Real.sin x ^ 2) ^ (s - 1) := by
  set f := fun x : ℝ => Real.cos x ^ 2 * (1 - 3/25 * Real.sin x ^ 2) ^ (s - 1)
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    apply Continuous.intervalIntegrable
    apply Continuous.mul (Real.continuous_cos.pow 2)
    apply Continuous.rpow_const (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
    intro x; left
    have := Real.sin_sq_le_one x
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    nlinarith
  rw [← integral_add_adjacent_intervals (hi 0 (π/2)) (hi (π/2) π)]
  have : ∫ x in π/2..π, f x = ∫ x in (0:ℝ)..π/2, f x := by
    have h := integral_comp_sub_left (a := π/2) (b := π) f π
    rw [show π - π = 0 by ring, show π - π/2 = π/2 by ring] at h
    rw [← h]
    apply integral_congr
    intro x _
    simp only [f, Real.cos_pi_sub, Real.sin_pi_sub, neg_sq]
  rw [this]; ring

end FangHuang.SG.Int
