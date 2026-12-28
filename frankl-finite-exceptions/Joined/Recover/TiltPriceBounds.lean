module

public import Joined.Recover.TiltCurvature
public import Joined.Recover.TiltEndpoints

@[expose] public section

open Finset

namespace Window.Recover

/-- When the signed linear drift is nonpositive, the one-label log
moment increment is bounded by its quadratic remainder. -/
theorem tilt_increment_quadratic {A L x : ℝ} (hA : 0 ≤ A) (hA' : A ≤ 2)
    (hL : |L| ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1) (hDrift : (A-1)*L ≤ 0) :
    tiltIncrement A L x ≤ 2*L^2*x := by
  have hAbs : |L*x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_right hL hx).trans (by rwa [one_mul])
  have hExp := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hAbs)
  have h := mul_le_mul_of_nonneg_left hExp hA
  have hX : x^2 ≤ x := by
    nlinarith only [mul_le_mul_of_nonneg_left hx' hx]
  have hQ := mul_le_mul hA' hX (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)
  have hQ' := mul_le_mul_of_nonneg_right hQ (sq_nonneg L)
  have hD := mul_nonpos_of_nonpos_of_nonneg hDrift hx
  unfold tiltIncrement
  nlinarith only [h,hQ',hD]

/-- The strengthened chord gives a loss proportional to the total
price, up to an error for the labels whose price exceeds one half. -/
theorem tilt_penalty_on_labels {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hW : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    {A L c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hC : c ≤ A*L^2*Real.exp (min 0 L)) (hEndpoint : tiltIncrement A L 1 ≤ c/8)
    (m : ℕ) (hBad : (S.filter (fun i => 1/2 < w i)).card ≤ m) :
    ∑ i ∈ S, tiltIncrement A L (w i) ≤
      -(c/8)*(∑ i ∈ S, w i)+(c/4)*(m : ℝ) := by
  classical
  have h (i : ι) (hi : i ∈ S) :
      tiltIncrement A L (w i) ≤ -(c/8)*w i+(if 1/2 < w i then c/4 else 0) := by
    obtain ⟨hp,hq⟩ := hW i hi
    have he : tiltIncrement A L (w i) ≤
        w i*tiltIncrement A L 1-c/2*w i*(1-w i) := by
      simpa only [tiltIncrement,mul_one] using exponential_chord (B := L) hA hC hp hq
    have hEp := mul_le_mul_of_nonneg_left hEndpoint hp
    by_cases hw : 1/2 < w i
    · rw [ite_eq_left hw]
      have hh := mul_nonneg (show 0 ≤ c/2*w i by positivity) (sub_nonneg.mpr hq)
      have hh' := mul_le_mul_of_nonneg_right hq hc
      nlinarith only [he,hEp,hh,hh']
    · rw [ite_eq_right hw,add_zero]
      have hh := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-w i by linarith only [not_lt.mp hw])
        (show 0 ≤ c/2*w i by positivity)
      nlinarith only [he,hEp,hh]
  have h' := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h'
  have hBad' : ((S.filter (fun i => 1/2 < w i)).card : ℝ) ≤ m := by exact_mod_cast hBad
  have hh := mul_le_mul_of_nonneg_right hBad' (show 0 ≤ c/4 by positivity)
  nlinarith only [h',hh]

end Window.Recover
