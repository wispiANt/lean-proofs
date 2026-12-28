module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Location.EndTailMoments

@[expose] public section

namespace Window.Location

open Filter Asymptotics

/-- The end rank remainder divided by its mean is smaller than any
fixed inverse power of the mean. -/
theorem clipping_tail_isLittleO {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (N : ℝ) :
    IsLittleO atTop (fun i => (3*√(s i)*Real.exp (-(1/8:ℝ)*(s i)^(1/3:ℝ)))/s i)
      (fun i => (s i)^(-N)) := by
  have hR := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hs
  have hE := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 1/8) (-(3*N))).comp_tendsto hR
  have hES : IsLittleO atTop (fun i => Real.exp (-(1/8:ℝ)*(s i)^(1/3:ℝ)))
      (fun i => (s i)^(-N)) := by
    apply hE.congr' EventuallyEq.rfl
    filter_upwards [hs.eventually_ge_atTop 1] with i hi
    change ((s i)^(1/3:ℝ))^(-(3*N)) = _
    rw [← Real.rpow_mul (zero_le_one.trans hi)]
    congr 1
    ring
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [hES.bound (show 0 < c/3 by positivity),hs.eventually_ge_atTop 1] with i hi hs₀
  have hs₁ : 0 < s i := zero_lt_one.trans_le hs₀
  have hS : √(s i) ≤ s i := by
    nth_rw 2 [← Real.sq_sqrt hs₁.le]
    have hh : 1 ≤ √(s i) := by simpa using Real.sqrt_le_sqrt hs₀
    nlinarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (s i))]
  have hA : 0 ≤ (s i)^(-N) := Real.rpow_nonneg hs₁.le _
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,abs_of_nonneg hA] at hi
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_of_nonneg hA]
  apply (div_le_iff₀ hs₁).2
  calc
    _ ≤ 3*(s i)*Real.exp (-(1/8:ℝ)*(s i)^(1/3:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by norm_num)) (Real.exp_pos _).le
    _ ≤ 3*(s i)*(c/3*(s i)^(-N)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end Window.Location
