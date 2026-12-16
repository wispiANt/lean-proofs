module

public import EK.Trig
public import EK.LocalSpec

@[expose] public section


open Real Finset EMC
namespace EK.Trig
noncomputable section

variable {α : Type*}

theorem mean_cos (s : Finset α) (f : α → ℝ) {u : ℝ} (hu : u ≤ 9)
    (hv : 40 * (∑ i ∈ s, f i ^ 2) ≤ s.card*u) :
    s.card * T u ≤ ∑ i ∈ s, cos (2*π*f i) := by
  have h := sum_le_sum (s := s) (fun i _ => tangent hu (2*π*f i))
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, mul_pow, sum_const, nsmul_eq_mul] at h
  have hp : (2*π)^2 ≤ (40:ℝ) := by nlinarith [pi_pos, pi_lt_d4]
  have hs : 0 ≤ ∑ i ∈ s, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hr := mul_nonpos_of_nonpos_of_nonneg (slope_neg u)
    (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hp hs).trans hv))
  linarith only [h,hr]

variable [Fintype α] {n : ℕ}

def radius (n : ℝ) := max ((1-117/(10*n))^2) ((27/100 : ℝ)^2) + (31/100 : ℝ)^2

theorem radius_bound (c : α → ℝ) (hn : Fintype.card α = n) (hn' : 13 ≤ n)
    (hc : ∀ i, |c i| ≤ 1/3) (hz : ∑ i, c i = 0)
    (hl : 13/15 ≤ ∑ i, c i^2) (hu : ∑ i, c i^2 ≤ 11/10) :
    ‖(∑ i, Complex.exp (↑(2*π*c i) * Complex.I)) / (n : ℂ)‖^2 ≤ radius n := by
  have h13 : 13 ≤ (n : ℝ) := by exact_mod_cast hn'
  have hp : 0 < (n : ℝ) := by linarith
  have low := mean_cos univ c (u := 44/13) (by norm_num) (by rw [card_univ,hn]; linarith)
  rw [card_univ,hn] at low
  have high := sum_le_sum (s := univ) (fun i _ => cos_upper (hc i))
  rw [sum_sub_distrib, sum_const, card_univ, hn, nsmul_eq_mul, ← mul_sum] at high
  have hT : -(27/100) ≤ T (44/13) := by norm_num [T]
  have hr : (∑ i, cos (2*π*c i)) / n ≤ 1-117/(10*(n:ℝ)) := by
    rw [div_le_iff₀ hp]
    have hh : 117/(10*(n:ℝ))*n = (117:ℝ)/10 := by field_simp
    linarith
  have hr' : -(27/100) ≤ (∑ i, cos (2*π*c i)) / n := by
    rw [le_div_iff₀ hp]; linarith [mul_le_mul_of_nonneg_left hT hp.le]
  have him := (abs_sum_le_sum_abs (fun i => sin (2*π*c i) - 56/100*(2*π*c i)) univ).trans
    (sum_le_sum fun i _ => sin_error (hc i))
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hz, mul_zero, mul_zero, sub_zero,
    sum_const, card_univ, hn, nsmul_eq_mul] at him
  have hi : |(∑ i, sin (2*π*c i)) / n| ≤ 31/100 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith
  rw [← Complex.ofReal_natCast, Complex.sq_norm, Complex.normSq_apply,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.re_sum, Complex.im_sum, ← sq, ← sq]
  simp only [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  apply add_le_add _ (sq_le_sq.mpr (hi.trans (le_abs_self _)))
  rcases le_total 0 ((∑ i, cos (2*π*c i)) / (n : ℝ)) with h|h
  · exact le_max_of_le_left (pow_le_pow_left₀ h hr 2)
  exact le_max_of_le_right (by nlinarith)

end
end EK.Trig
