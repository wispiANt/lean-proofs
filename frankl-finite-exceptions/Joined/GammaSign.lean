module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Joined.ExponentEnvelope
public import Joined.GammaCurvature

@[expose] public section

/-! The weighted gamma ratio crosses the threshold at most once. -/

open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

namespace Diffuse

private theorem gammaN₁_kernel (x : ℝ) :
    gammaN₁ x = x ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (x * t) := by
  rw [exp_remainder_integral]
  unfold gammaN₁
  ring

private theorem integral_linear_weight :
    (∫ t in (0 : ℝ)..1, 1 - t) = 1 / 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => t) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _), integral_one, integral_id]
  norm_num

private theorem gammaN₁_kernel_bounds {x l u : ℝ}
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, l ≤ x * t)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, x * t ≤ u) :
    x ^ 2 / 2 * Real.exp l ≤ gammaN₁ x ∧
    gammaN₁ x ≤ x ^ 2 / 2 * Real.exp u := by
  have hc (v : ℝ) : Continuous (fun t : ℝ => (1 - t) * Real.exp v) := by fun_prop
  have hf : Continuous (fun t : ℝ => (1 - t) * Real.exp (x * t)) := by fun_prop
  have hI (v : ℝ) : (∫ t in (0 : ℝ)..1, (1 - t) * Real.exp v) = (1/2) * Real.exp v := by
    rw [intervalIntegral.integral_mul_const, integral_linear_weight]
  have hL := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((hc l).intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hl t ht)) (sub_nonneg.mpr ht.2))
  have hU := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable _ _) ((hc u).intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu t ht)) (sub_nonneg.mpr ht.2))
  rw [hI] at hL hU
  rw [gammaN₁_kernel]
  constructor
  · convert mul_le_mul_of_nonneg_left hL (sq_nonneg x) using 1
    ring
  · convert mul_le_mul_of_nonneg_left hU (sq_nonneg x) using 1
    ring

private theorem gammaLogRatio_bound (b : ℝ) {x : ℝ} (hx : 0 < x) :
    |gammaLogRatio b x| ≤ (|1 - b| + 1) * x := by
  have h1 := gammaN₁_kernel_bounds (x := x) (l := 0) (u := x)
    (fun t ht => mul_nonneg hx.le ht.1)
    (fun t ht => mul_le_of_le_one_right hx.le ht.2)
  have h2 := gammaN₁_kernel_bounds (x := -x) (l := -x) (u := 0)
    (fun t ht => by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr ht.2)])
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) ht.1)
  rw [Real.exp_zero, mul_one] at h1
  rw [neg_sq, Real.exp_zero, mul_one] at h2
  have h2' : x ^ 2 / 2 ≤ gammaN₂ x ∧ gammaN₂ x ≤ x ^ 2 / 2 * Real.exp x := by
    rw [gammaN₂_eq]
    constructor
    · have h := mul_le_mul_of_nonneg_left h2.1 (Real.exp_nonneg x)
      rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left h2.2 (Real.exp_nonneg x)
  have hlog (y : ℝ) (hy : x ^ 2 / 2 ≤ y ∧ y ≤ x ^ 2 / 2 * Real.exp x) :
      Real.log (x ^ 2 / 2) ≤ Real.log y ∧ Real.log y ≤ Real.log (x ^ 2 / 2) + x := by
    have hp : 0 < x ^ 2 / 2 := by positivity
    refine ⟨Real.log_le_log hp hy.1, ?_⟩
    have h := Real.log_le_log (hp.trans_le hy.1) hy.2
    rwa [Real.log_mul hp.ne' (Real.exp_pos x).ne', Real.log_exp] at h
  have h₁ := hlog _ h1
  have h₂ := hlog _ h2'
  have habs : |Real.log (gammaN₁ x) - Real.log (gammaN₂ x)| ≤ x :=
    abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  unfold gammaLogRatio
  calc
    _ = |(1 - b) * x + (Real.log (gammaN₁ x) - Real.log (gammaN₂ x))| := by ring_nf
    _ ≤ |(1 - b) * x| + |Real.log (gammaN₁ x) - Real.log (gammaN₂ x)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_pos hx, add_mul, one_mul]; gcongr

theorem gammaLogRatio_zero (b : ℝ) : gammaLogRatio b 0 = 0 := by
  simp [gammaLogRatio, gammaN₁, gammaN₂]

theorem gammaLogRatio_strictConvex (b : ℝ) : StrictConvexOn ℝ (Ici 0) (gammaLogRatio b) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici _)
  · intro x hx
    rcases (mem_Ici.mp hx).eq_or_lt with rfl | hx₀
    · change Tendsto (gammaLogRatio b) (𝓝[Ici 0] 0) (𝓝 (gammaLogRatio b 0))
      rw [gammaLogRatio_zero]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hC : Tendsto (fun x : ℝ => (|1 - b| + 1) * x) (𝓝[Ici 0] 0) (𝓝 0) := by
        simpa using (continuous_id.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto.const_mul (|1 - b| + 1)
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hC
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht
      · simp [gammaLogRatio_zero]
      · simpa [Real.norm_eq_abs] using gammaLogRatio_bound b ht
    · exact (gammaLogRatio_cont_at_pos hx₀).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact gammaLogRatio_deriv2_pos hx

theorem gammaLogRatio_segment (b : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    gammaLogRatio b x < (x / y) * gammaLogRatio b y := by
  have hy := hx.trans hxy
  have hu : 0 < x / y := div_pos hx hy
  have hv : 0 < 1 - x / y := sub_pos.mpr ((div_lt_one hy).mpr hxy)
  have hw := (gammaLogRatio_strictConvex b).2 (show (0 : ℝ) ∈ Ici 0 by simp)
    (show y ∈ Ici 0 from hy.le) hy.ne hv hu (sub_add_cancel 1 (x / y))
  simp only [smul_eq_mul, mul_zero, zero_add, gammaLogRatio_zero] at hw
  rwa [div_mul_cancel₀ _ hy.ne'] at hw

end Diffuse
