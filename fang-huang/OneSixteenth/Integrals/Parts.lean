module
public import Mathlib

@[expose] public section

/-! Step 3: integration by parts against `-cot`:
`∫_0^π G_r/sin² = 2 p r ∫_0^π cos² (1 - p sin²)^(r-1)`, `p = 3/25`, `r ≥ 1`. -/

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace FangHuang.SG.Int

noncomputable def Gr (r x : ℝ) : ℝ := 1 - (1 - 3/25 * Real.sin x ^ 2) ^ r

lemma q_pos (x : ℝ) : 0 < 1 - 3/25 * Real.sin x ^ 2 := by
  have := Real.sin_sq_le_one x; linarith

lemma Gr_cont {r : ℝ} (hr : 0 ≤ r) : Continuous (Gr r) := by
  unfold Gr
  exact continuous_const.sub (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr hr))

lemma Gr_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ Gr r x := by
  unfold Gr
  have := Real.sin_sq_le_one x
  have : (1 - 3/25 * Real.sin x ^ 2) ^ r ≤ 1 :=
    Real.rpow_le_one (q_pos x).le (by nlinarith [sq_nonneg (Real.sin x)]) hr
  linarith

lemma Gr_le {r : ℝ} (hr : 1 ≤ r) (x : ℝ) : Gr r x ≤ r * (3/25) * Real.sin x ^ 2 := by
  unfold Gr
  have hs : -1 ≤ -(3/25 * Real.sin x ^ 2) := by have := Real.sin_sq_le_one x; linarith
  have := one_add_mul_self_le_rpow_one_add hs hr
  rw [show 1 + -(3/25 * Real.sin x ^ 2) = 1 - 3/25 * Real.sin x ^ 2 by ring] at this
  linarith

lemma Gr_div_bound {r : ℝ} (hr : 1 ≤ r) (x : ℝ) :
    0 ≤ Gr r x / Real.sin x ^ 2 ∧ Gr r x / Real.sin x ^ 2 ≤ r * (3/25) := by
  refine ⟨div_nonneg (Gr_nonneg (by linarith) x) (sq_nonneg _), ?_⟩
  rcases eq_or_ne (Real.sin x) 0 with h | h
  · simp [h]; positivity
  · rw [div_le_iff₀ (by positivity)]; exact Gr_le hr x

lemma Gr_div_meas {r : ℝ} (hr : 0 ≤ r) : Measurable fun x => Gr r x / Real.sin x ^ 2 :=
  (Gr_cont hr).measurable.div (by fun_prop)

lemma Gr_div_intervalIntegrable {r : ℝ} (hr : 1 ≤ r) (a b : ℝ) :
    IntervalIntegrable (fun x => Gr r x / Real.sin x ^ 2) volume a b := by
  apply (intervalIntegrable_const (c := r * (3/25))).mono_fun'
    (Gr_div_meas (by linarith)).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  obtain ⟨h1, h2⟩ := Gr_div_bound hr x
  show ‖Gr r x / Real.sin x ^ 2‖ ≤ r * (3/25)
  rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2

lemma Gr_divsin_cont {r : ℝ} (hr : 1 ≤ r) : Continuous fun x => Gr r x / Real.sin x := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne (Real.sin x) 0 with h | h
  · have hb : ∀ y, ‖Gr r y / Real.sin y‖ ≤ r * (3/25) * |Real.sin y| := by
      intro y
      rcases eq_or_ne (Real.sin y) 0 with h' | h'
      · simp [h']
      · rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Gr_nonneg (by linarith) y),
          div_le_iff₀ (abs_pos.mpr h')]
        have := Gr_le hr y
        rw [mul_assoc, ← sq, sq_abs]; linarith
    have ht : Tendsto (fun y => r * (3/25) * |Real.sin y|) (𝓝 x) (𝓝 0) := by
      have hc : Continuous fun y => r * (3/25) * |Real.sin y| := by fun_prop
      convert hc.tendsto x using 2
      rw [h, abs_zero, mul_zero]
    show Tendsto (fun y => Gr r y / Real.sin y) (𝓝 x) (𝓝 (Gr r x / Real.sin x))
    rw [h, div_zero]
    exact squeeze_zero_norm hb ht
  · exact ((Gr_cont (by linarith)).continuousAt).div Real.continuous_sin.continuousAt h

lemma Psi_deriv {r x : ℝ} (hr : 1 ≤ r) (h : Real.sin x ≠ 0) :
    HasDerivAt (fun y => -(Real.cos y * (Gr r y / Real.sin y)))
      (Gr r x / Real.sin x ^ 2 - 2 * (3/25) * r *
        (Real.cos x ^ 2 * (1 - 3/25 * Real.sin x ^ 2) ^ (r - 1))) x := by
  have hq : HasDerivAt (fun y => 1 - 3/25 * Real.sin y ^ 2)
      (-(3/25 * (2 * Real.sin x * Real.cos x))) x := by
    have := ((Real.hasDerivAt_sin x).pow 2).const_mul (3/25:ℝ) |>.const_sub 1
    convert this using 1; push_cast; ring
  have hG : HasDerivAt (Gr r)
      (-(-(3/25 * (2 * Real.sin x * Real.cos x)) * r * (1 - 3/25 * Real.sin x ^ 2) ^ (r - 1))) x :=
    (hq.rpow_const (Or.inr hr)).const_sub 1
  have hd := ((Real.hasDerivAt_cos x).mul (hG.div (Real.hasDerivAt_sin x) h)).neg
  convert hd using 1
  have hsc := Real.sin_sq_add_cos_sq x
  simp only [Pi.div_apply]
  field_simp
  linear_combination (-25 * Gr r x) * hsc

theorem parts {r : ℝ} (hr : 1 ≤ r) :
    ∫ x in (0:ℝ)..π, Gr r x / Real.sin x ^ 2 =
      2 * (3/25) * r * ∫ x in (0:ℝ)..π, Real.cos x ^ 2 * (1 - 3/25 * Real.sin x ^ 2) ^ (r - 1) := by
  have hw : Continuous fun x => Real.cos x ^ 2 * (1 - 3/25 * Real.sin x ^ 2) ^ (r - 1) :=
    (Real.continuous_cos.pow 2).mul
      (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith)))
  have hint : IntervalIntegrable (fun x => Gr r x / Real.sin x ^ 2 - 2 * (3/25) * r *
      (Real.cos x ^ 2 * (1 - 3/25 * Real.sin x ^ 2) ^ (r - 1))) volume 0 π :=
    (Gr_div_intervalIntegrable hr 0 π).sub ((hw.const_mul _).intervalIntegrable _ _)
  have := integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    (((Real.continuous_cos.mul (Gr_divsin_cont hr)).neg).continuousOn)
    (fun x hx => Psi_deriv hr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne') hint
  norm_num [Real.sin_pi] at this
  rw [intervalIntegral.integral_sub (Gr_div_intervalIntegrable hr 0 π)
    ((hw.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at this
  linarith

end FangHuang.SG.Int
