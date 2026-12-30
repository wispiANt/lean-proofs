module
public import Rainbow.Optimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Rainbow
open Real

theorem exp_four {z d : ℝ} (hz : 0 ≤ z) (hd : 0 < d) (h : d < z^2) :
    d*d < exp (4*z) := by
  have e : z ≤ exp z := by linarith [add_one_le_exp z]
  have e' := pow_le_pow_left₀ hz e 4
  rw [← exp_nat_mul] at e'
  norm_num at e'
  apply lt_of_lt_of_le _ e'
  nlinarith [mul_lt_mul_of_pos_left h hd, mul_lt_mul_of_pos_right h (show 0 < z^2 by linarith)]

theorem barrier {x d t k l : ℝ} (hx : 0 < x) (hd : 0 < d)
    (hL : x*d/2048 ≤ l) (hlarge : d < (x^3*d/2048)^2)
    (ht : t+1 ≤ d*d) (hk : t-k ≤ (1-8*x)*d*l) :
    (t+1) * exp (x*(1+4*x)/d * (t-k)) < exp (x*l) := by
  have hl : 0 ≤ l := le_trans (by positivity) hL
  have hz := exp_four (by positivity) hd hlarge
  rw [← lt_div_iff₀ (exp_pos _),← exp_sub]
  apply (ht.trans_lt hz).trans_le
  rw [exp_le_exp]
  have a := mul_le_mul_of_nonneg_left hk (show 0 ≤ x*(1+4*x)/d by positivity)
  rw [show x*(1+4*x)/d*((1-8*x)*d*l) = x*(1+4*x)*(1-8*x)*l by field_simp] at a
  linarith [mul_le_mul_of_nonneg_left hL (sq_nonneg x), show 0 ≤ x^3*l by positivity]

theorem slope {x d t k l : ℝ} (hx : 0 < x) (hu : x < 1/8) (hd : 0 < d)
    (ht : d*d ≤ 64*t) (hL : l ≤ x*d/1024) (hlarge : 512 ≤ x*d)
    (hk : t-k ≤ d*l) :
    (t+d)*(exp x-1) < x*(1+4*x)/d * ((2*k+1-t)*d) := by
  have ht' : 0 < t := by nlinarith
  have sl : t-k ≤ x*t/16 := by
    linarith [mul_le_mul_of_nonneg_left hL hd.le,mul_le_mul_of_nonneg_left ht hx.le]
  have sd : d ≤ x*t/8 := by
    linarith [mul_le_mul_of_nonneg_left ht hx.le,mul_le_mul_of_nonneg_left hlarge hd.le]
  have he : exp x-1 ≤ x*(1+2*x) := by
    have h := exp_bound_div_one_sub_of_interval hx.le (by linarith)
    rw [le_div_iff₀ (by linarith : 0 < 1-x)] at h
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-x)
    linarith [sq_nonneg x,mul_le_mul_of_nonneg_left hu.le (sq_nonneg x)]
  rw [show x*(1+4*x)/d * ((2*k+1-t)*d) = x*(1+4*x)*(2*k+1-t) by field_simp]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (show 0 ≤ t+d by positivity))
  rw [show (t+d)*(x*(1+2*x)) = x*((t+d)*(1+2*x)) by ring, mul_assoc]
  apply mul_lt_mul_of_pos_left _ hx
  have a := mul_le_mul_of_nonneg_right sd (show 0 ≤ 1+2*x by positivity)
  have b := mul_le_mul_of_nonneg_right sl (show 0 ≤ 1+4*x by positivity)
  linarith [mul_lt_mul_of_pos_right hu (show 0 < x*t by positivity),show 0 < x*t by positivity]

theorem large_cutoff {x : ℝ} (hx : 0 < x) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → 65 ≤ d ∧ 2048 ≤ x*(d:ℝ) ∧
      (d:ℝ) < (x^3*d/2048)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 65 (max (2048/x) ((2048/x^3)^2)))
  refine ⟨N,fun d hd => ?_⟩
  have hn : (N:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h,h'⟩ := max_lt_iff.mp (hN.trans_le hn)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp h'
  rw [div_lt_iff₀ hx] at ha
  refine ⟨by exact_mod_cast h.le,by linarith,?_⟩
  rw [div_pow,div_lt_iff₀ (by positivity)] at hb
  rw [div_pow,lt_div_iff₀ (by norm_num)]
  linarith [mul_lt_mul_of_pos_right hb (show 0 < (d:ℝ) by linarith)]

end Rainbow
