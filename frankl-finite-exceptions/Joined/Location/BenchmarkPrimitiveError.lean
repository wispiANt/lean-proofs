module

public import Mathlib.Analysis.Calculus.MeanValue
public import Joined.Location.BenchmarkSummation

@[expose] public section

namespace Location

open Set

private theorem benchmark_gaussian_exp_difference (b : ℝ) :
    |Real.exp (-b^2/2) - 1| ≤ b^2/2 := by
  have h₁ : Real.exp (-b^2/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg b])
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith only [Real.add_one_le_exp (-b^2/2)]

/-- The first-order CDF expansion at the midpoint, with a cubic remainder. -/
theorem benchmark_gaussian_cdf_error (b : ℝ) :
    |Real.sqrt (2*Real.pi) * (LastTools.Phi b - 1/2) - b| ≤ |b| ^ 3/2 := by
  let C := Real.sqrt (2*Real.pi)
  have hC : 0 < C := by dsimp [C]; positivity
  let f (t : ℝ) := C * (LastTools.Phi t - 1/2) - t
  let I := Set.Icc (-|b|) |b|
  have hder (t : ℝ) : HasDerivAt f (Real.exp (-t^2/2)-1) t := by
    have h := (((LastTools.hasDerivAt_Phi t).sub_const (1/2)).const_mul C).sub (hasDerivAt_id t)
    have he : C * LastTools.phi t = Real.exp (-t^2/2) := by
      change C * (Real.exp (-t^2/2)/C) = _
      rw [mul_div_cancel₀ _ hC.ne']
    rw [he] at h
    convert h using 1
    funext z
    simp [f]
  have hbound (t : ℝ) (ht : t ∈ I) : ‖Real.exp (-t^2/2)-1‖ ≤ |b| ^ 2/2 := by
    rw [Real.norm_eq_abs]
    exact (benchmark_gaussian_exp_difference t).trans
      (div_le_div_of_nonneg_right
        (by rw [← sq_abs t]; exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (abs_le.mpr ht))
        (by norm_num))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hder t).hasDerivWithinAt) hbound (convex_Icc _ _)
    (show (0 : ℝ) ∈ I from ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩)
    (show b ∈ I from abs_le.mp le_rfl)
  have hf : f 0 = 0 := by simp [f, LastTools.Phi_zero]
  rw [hf, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc
    _ ≤ |b| ^ 2 / 2 * |b| := h
    _ = _ := by ring

/-- The skew primitive differs from its value at zero by O(b²). -/
theorem benchmark_gaussian_skew_error (b : ℝ) :
    |(1-b^2) * Real.exp (-b^2/2)-1| ≤ (3/2)*b^2 := by
  have he : 0 ≤ Real.exp (-b^2/2) := (Real.exp_pos _).le
  have he₁ : Real.exp (-b^2/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg b])
  calc
    _ = |(Real.exp (-b^2/2)-1) + (-(b^2) * Real.exp (-b^2/2))| := by congr 1; ring
    _ ≤ |Real.exp (-b^2/2)-1| + |-(b^2)*Real.exp (-b^2/2)| := abs_add_le ..
    _ ≤ b^2/2 + b^2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg b), abs_of_nonneg he]
      exact add_le_add (benchmark_gaussian_exp_difference b) (mul_le_of_le_one_right (sq_nonneg b) he₁)
    _ = _ := by ring

/-- For a band left endpoint below −1, both omitted Gaussian integrals are
controlled by the same exponential. -/
theorem benchmark_primitive_left_tail (κ l : ℝ) (hl : l ≤ -1) :
    |benchmarkPrimitive κ l| ≤ (1 + |κ| * (1+l^2))*Real.exp (-l^2/2) := by
  let C := Real.sqrt (2*Real.pi)
  have hC : 0 < C := by dsimp [C]; positivity
  have hPhi := LastTools.Phi_nonneg l
  have hM := LastTools.mills_neg l
  have hG : C * LastTools.phi l = Real.exp (-l^2/2) := by
    change C * (Real.exp (-l^2/2)/C) = _
    rw [mul_div_cancel₀ _ hC.ne']
  have hB : C * LastTools.Phi l ≤ Real.exp (-l^2/2) := by
    rw [← hG]
    apply mul_le_mul_of_nonneg_left _ hC.le
    nlinarith only [hM, mul_nonneg hPhi (show 0 ≤ -1-l by linarith)]
  have hA : |1 - l^2| ≤ 1 + l^2 := by
    exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg l]⟩
  calc
    _ ≤ |C * LastTools.Phi l| + |κ * ((1-l^2)*Real.exp (-l^2/2))| := abs_add_le ..
    _ ≤ Real.exp (-l^2/2) + |κ| * ((1+l^2)*Real.exp (-l^2/2)) := by
      rw [abs_of_nonneg (mul_nonneg hC.le hPhi), abs_mul, abs_mul,
        abs_of_nonneg (Real.exp_pos _).le]
      exact add_le_add hB (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le) (abs_nonneg κ))
    _ = _ := by ring

/-- Scale the primitive by σ to isolate exactly the bounded-λ benchmark
numerator. The remaining errors vanish when p → 0 and b = O(1/σ). -/
theorem benchmark_primitive_midpoint_error (σ p x b : ℝ)
    (hσ : 0 < σ) (hp : p ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 1) :
    let κ := (1-2*p)*(1-2*x)/(6*σ)
    |σ * (benchmarkPrimitive κ b - Real.sqrt (2*Real.pi)/2) -
      (σ*b + (1-2*x)/6)| ≤ σ*(|b| ^ 3/2) + b^2/4 + p/3 := by
  intro κ
  let C := Real.sqrt (2*Real.pi)
  let S := (1-b^2)*Real.exp (-b^2/2)
  have hp' : |1-2*p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hx' : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hκEq : σ*κ = (1-2*p)*(1-2*x)/6 := by dsimp [κ]; field_simp
  have hκ : |σ*κ| ≤ 1/6 := by
    rw [hκEq, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (6 : ℝ)), abs_mul]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa using mul_le_mul hp' hx' (abs_nonneg _) zero_le_one
  have hBias : |σ*κ - (1-2*x)/6| ≤ p/3 := by
    rw [hκEq, show (1-2*p)*(1-2*x)/6 - (1-2*x)/6 = -(p/3)*(1-2*x) by ring,
      abs_mul, abs_neg, abs_of_nonneg (div_nonneg hp.1 (by norm_num))]
    exact mul_le_of_le_one_right (div_nonneg hp.1 (by norm_num)) hx'
  calc
    _ = |σ * (C * (LastTools.Phi b - 1/2)-b) +
      (σ*κ * (S-1) + (σ*κ - (1-2*x)/6))| := by
        congr 1
        dsimp [benchmarkPrimitive, C, S]
        ring
    _ ≤ |σ * (C * (LastTools.Phi b - 1/2)-b)| +
      |σ*κ * (S-1) + (σ*κ - (1-2*x)/6)| := abs_add_le ..
    _ ≤ σ*(|b| ^ 3/2) + ((1/6)*((3/2)*b^2) + p/3) := by
      rw [abs_mul, abs_of_pos hσ]
      exact add_le_add (mul_le_mul_of_nonneg_left (benchmark_gaussian_cdf_error b) hσ.le)
        ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul hκ (benchmark_gaussian_skew_error b) (abs_nonneg _) (by norm_num))
          hBias))
    _ = _ := by ring

/-- At the logarithmic left edge the Gaussian tail is negligible even after
multiplying by the standard deviation. -/
theorem benchmark_log_band_tail (σ κ l : ℝ) (hσ : 1 ≤ σ) (hlog : 24 ≤ Real.log σ)
    (hl₁ : -σ ≤ l) (hl₂ : l ≤ -(Real.log σ)/2) (hκ : σ*|κ| ≤ 1) :
    σ * |benchmarkPrimitive κ l| ≤ 3/σ := by
  have hσ' : 0 < σ := zero_lt_one.trans_le hσ
  have hl : l ≤ -1 := by linarith only [hlog, hl₂]
  have hs : l^2 ≤ σ^2 := by
    rw [← neg_sq l]
    exact (sq_le_sq₀ (by linarith only [hl]) hσ'.le).2 (by linarith only [hl₁])
  have hr : (Real.log σ)^2/4 ≤ l^2 := by
    rw [← neg_sq l, show (Real.log σ)^2 / 4 = (Real.log σ / 2)^2 by ring]
    exact (sq_le_sq₀ (by linarith only [hlog]) (by linarith only [hl])).2 (by linarith only [hl₂])
  have hh : -l^2/2 ≤ -3*Real.log σ := by
    nlinarith only [hr, mul_nonneg (show 0 ≤ Real.log σ by linarith only [hlog])
      (show 0 ≤ Real.log σ - 24 by linarith only [hlog])]
  have he : Real.exp (-l^2/2) ≤ 1/σ^3 := by
    apply (Real.exp_le_exp.mpr hh).trans_eq
    rw [show -3*Real.log σ = -((3:ℕ) * Real.log σ) by norm_num, Real.exp_neg,
      ← Real.log_pow, Real.exp_log (by positivity)]
    exact (one_div _).symm
  have hS : σ*(1+|κ| * (1+l^2)) ≤ 3*σ^2 := by
    have h := mul_le_mul_of_nonneg_right hκ (show 0 ≤ 1+l^2 by positivity)
    have hσsq := mul_le_mul_of_nonneg_right hσ hσ'.le
    nlinarith only [h, hs, hσsq, hσ]
  calc
    _ ≤ σ*((1+|κ| * (1+l^2))*Real.exp (-l^2/2)) :=
      mul_le_mul_of_nonneg_left (benchmark_primitive_left_tail κ l hl) hσ'.le
    _ = (σ*(1+|κ| * (1+l^2)))*Real.exp (-l^2/2) := by ring
    _ ≤ (3*σ^2)*(1/σ^3) :=
      mul_le_mul hS he (Real.exp_pos _).le (by positivity)
    _ = _ := by field_simp

end Location
