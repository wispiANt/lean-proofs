module
public import Curvature

@[expose] public section
noncomputable section
namespace Barvinok.Shape
open Real Set

theorem line_upper {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (m : ℕ) :
    B q ≤ (1/2 + m/2 * log 2) * q + 1/(2*2^m) := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < 1/((2:ℝ)^m * q))
  rw [log_div one_ne_zero (by positivity), log_one, log_mul (by positivity) hq.ne',log_pow] at h
  have e := mul_le_mul_of_nonneg_right h hq.le
  rw [sub_mul, sub_mul, show 1 / ((2:ℝ)^m * q) * q = 1/2^m by field_simp] at e
  rw [show (1:ℝ)/(2*2^m) = (1/2^m)/2 by ring]
  linarith [(sandwich hq hu).2]

theorem B_nonneg {q : ℝ} (hq : 0 < q) (hu : q ≤ 1) : 0 ≤ B q := by
  have e := mul_nonpos_of_nonneg_of_nonpos hq.le (log_nonpos hq.le hu)
  linarith [(sandwich hq hu).1]

theorem slope_lower {s : ℝ} (hs : 0 < s) (hd : s ≤ 1/1000000000) :
    9.8 ≤ deriv B s := by
  have hu : s ≤ 1 := by linarith
  have hlog : log s ≤ -29*log 2 := by
    have h := log_le_log hs (show s ≤ ((2:ℝ)^29)⁻¹ by norm_num; linarith)
    rw [log_inv, log_pow] at h
    norm_num at h
    linarith
  have hB : B s ≤ 1/1000000 := by
    have e := line_upper hs hu 20
    norm_num at e
    linarith [mul_le_mul_of_nonneg_right log_two_lt_d9.le hs.le]
  have h := tangent (s := s) (x := 1/32) (u := 1/32) (c := 0.49) (d := 0)
    ⟨hs,by linarith⟩ ⟨by norm_num, le_rfl⟩ (by
      intro z hz
      have := hz.1
      rw [le_div_iff₀ (by positivity : 0 < 2+z)]
      linarith [hz.2])
  have h1 := (sandwich (show (0:ℝ) < 1/32 by norm_num) (by norm_num)).1
  have he : log (1/32) = -5*log 2 := by
    rw [show (1:ℝ)/32 = ((2:ℝ)^5)⁻¹ by norm_num, log_inv, log_pow]
    norm_num
  unfold curve at h
  rw [he] at h h1
  by_contra! he'
  have h2 := mul_lt_mul_of_pos_right he' (show 0 < 1/32-s by linarith)
  linarith [log_two_gt_d9]

theorem slope_small {s : ℝ} (hs : 0 < s) (hd : s ≤ 1/1000000000) :
    s * (deriv B s)^2 ≤ 1/1000000 := by
  have hu : s ≤ 1 := by linarith
  have h : deriv B s ≤ 1 - log s / 2 := by
    apply le_of_mul_le_mul_right _ hs
    linarith [slope_upper hs hu, (sandwich hs hu).2]
  have hz := sqrt_pos_of_pos hs
  have hz' : √s ≤ 1/30000 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have e := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1/((2:ℝ)^14*√s))
  rw [log_div one_ne_zero (by positivity), log_one, log_mul (by positivity) hz.ne',
    log_pow, log_sqrt hs.le] at e
  norm_num at e
  rw [show (√s)⁻¹ * (1 / 16384) = 1/(16384*√s) by field_simp] at e
  have h2 : deriv B s ≤ 10 + 1/(16384*√s) := by linarith [log_two_lt_d9]
  have h3 := mul_le_mul_of_nonneg_left h2 hz.le
  rw [mul_add, show √s * (1/(16384*√s)) = 1/16384 by field_simp] at h3
  have h4 : √s * deriv B s ≤ 1/1000 := by linarith
  have h5 := pow_le_pow_left₀ (mul_nonneg hz.le
    (show 0 ≤ deriv B s by linarith [slope_lower hs hd])) h4 2
  rw [mul_pow, sq_sqrt hs.le] at h5
  exact h5.trans (by norm_num)

end Barvinok.Shape

namespace Barvinok.Shape
open Real Set

theorem strong_tangent {s q : ℝ} (hs : 0 < s) (hd : s ≤ 1/1000000000)
    (hq : 0 < q) (hsmall : q*(deriv B s)^2 ≤ 1/64) :
    B q ≤ B s + deriv B s * (q-s) - 8*(deriv B s)^2 * (q-s)^2 := by
  let β := deriv B s
  have hb : 9.8 ≤ β := slope_lower hs hd
  have hb' : 0 < β := by linarith
  have hs' : s*β^2 ≤ 1/64 := (slope_small hs hd).trans (by norm_num)
  have h := tangent (s := s) (x := q) (u := 1/64 / β^2) (c := 0) (d := 8*β^2)
    ⟨hs,(le_div_iff₀ (by positivity)).mpr hs'⟩ ⟨hq,(le_div_iff₀ (by positivity)).mpr hsmall⟩
    (by
      intro z hz
      have hz' := hz.1
      have hu := (le_div_iff₀ (by positivity : 0 < β^2)).mp hz.2
      have hz1 : z ≤ 1 := by nlinarith [mul_nonneg hz'.le (show 0 ≤ β^2-1 by nlinarith)]
      have hl : (1:ℝ)/3 ≤ 1/(2+z) := by rw [le_div_iff₀ (by positivity : 0 < 2+z)]; linarith
      exact le_trans (by linarith) hl)
  unfold curve at h
  unfold β at h
  linarith

theorem large_q {q β : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hb : 9.8 ≤ β) (hl : 1/64 ≤ q*β^2) : B q ≤ 0.6*β*q := by
  have hb' : 0 < β := by linarith
  have h : (1/q) ≤ (8*β)^2 := by rw [div_le_iff₀ hq]; linarith
  have e := log_le_log (by positivity) h
  rw [one_div, log_inv, log_pow] at e
  have a := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (8*β)/(2^7))
  rw [log_div (by positivity) (by positivity), log_pow] at a
  norm_num at e a
  have b : 1 - log q/2 ≤ 0.6*β := by linarith [log_two_lt_d9]
  linarith [(sandwich hq hu).2, mul_le_mul_of_nonneg_right b hq.le]

theorem small_lambda {s : ℝ} (hs : 0 < s) (hd : s ≤ 1/1000000000) :
    0 ≤ s * deriv B s ∧ s * deriv B s ≤ 1/1000000 := by
  have hb := slope_lower hs hd
  refine ⟨mul_nonneg hs.le (by linarith), ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : deriv B s ≤ (deriv B s)^2)
    hs.le) (slope_small hs hd)
end Barvinok.Shape
