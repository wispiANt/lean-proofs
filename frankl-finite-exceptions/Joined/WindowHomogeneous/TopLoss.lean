module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.WindowHomogeneous.NodeTail

@[expose] public section

/-! 18.8, the size of the bound of `top_bound`: `aR'·4e^{-aR'²/1728} ≤ κτ` for `a ≥ 6`,
also with a power of `aR'` for the moments of 18.3 (ii). -/

namespace WindowHomogeneous

open Filter Set
open scoped Topology

theorem winR_sq {R τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (winR R τ)^2 = R^2*Real.log (1/τ) := by
  unfold winR
  rw [mul_pow,Real.sq_sqrt (Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith))]

theorem exp_winR {R τ c : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    Real.exp (-(c*(winR R τ)^2)) = τ^(c*R^2) := by
  rw [winR_sq hτ hτ₁,Real.rpow_def_of_pos hτ,one_div,Real.log_inv]
  congr 1; ring

/-- `x^p e^{-x} ≤ p!`. -/
theorem pow_mul_exp_neg_le (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x^p*Real.exp (-x) ≤ p.factorial := by
  have h := Real.pow_div_factorial_le_exp x hx p
  have hf : (0:ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- `(aR')^p e^{-caR'²} ≤ C τ²` for `a ≥ a₀`, uniformly in `a`. -/
theorem size_exp_small {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (p : ℕ) {a τ : ℝ}
    (ha : 6/c ≤ a) (hτ : 0 < τ) (hτ₁ : τ ≤ Real.exp (-1)) :
    (a*winR R τ)^p*Real.exp (-(c*a*(winR R τ)^2)) ≤ p.factorial*(2/c)^p*τ^3 := by
  have hτ₂ : τ ≤ 1 := hτ₁.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog : 1 ≤ Real.log (1/τ) := by
    rw [one_div,Real.log_inv]
    have := Real.log_le_log hτ hτ₁
    rw [Real.log_exp] at this; linarith
  have hs := winR_sq (R := R) hτ hτ₂
  set H := winR R τ with hH
  have hR₂ : 1 ≤ R^2 := one_le_pow₀ hR
  have hL : Real.log (1/τ) ≤ H^2 := by rw [hs]; nlinarith
  have hH₀ : 0 ≤ H := by rw [hH]; unfold winR; positivity
  have hH₁ : 1 ≤ H := by nlinarith
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hca : 6 ≤ c*a := by rwa [div_le_iff₀ hc,mul_comm] at ha
  have hx : 0 ≤ c*a*H^2/2 := by positivity
  have h₁ : (a*H)^p ≤ (2/c)^p*(c*a*H^2/2)^p := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ p
    have : 2/c*(c*a*H^2/2) = a*H*H := by field_simp
    rw [this]; exact le_mul_of_one_le_right (by positivity) hH₁
  have h₂ : Real.exp (-(c*a*H^2/2)) ≤ τ^3 := by
    have : τ^3 = Real.exp (-(3*Real.log (1/τ))) := by
      rw [one_div,Real.log_inv,show -(3*-Real.log τ) = ((3:ℕ):ℝ)*Real.log τ by push_cast; ring,
        Real.exp_nat_mul,Real.exp_log hτ]
    rw [this,Real.exp_le_exp,neg_le_neg_iff]
    nlinarith
  calc
    _ ≤ (2/c)^p*(c*a*H^2/2)^p*(Real.exp (-(c*a*H^2/2))*Real.exp (-(c*a*H^2/2))) := by
      rw [← Real.exp_add,show -(c*a*H^2/2)+-(c*a*H^2/2) = -(c*a*H^2) by ring]
      exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = (2/c)^p*((c*a*H^2/2)^p*Real.exp (-(c*a*H^2/2)))*Real.exp (-(c*a*H^2/2)) := by ring
    _ ≤ (2/c)^p*p.factorial*τ^3 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le p hx) (by positivity))
        h₂ (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- 18.8: the bound of `top_bound` with `top_pass_small` is at most `C τ³`. -/
theorem top_loss_small {R : ℝ} (hR : 1 ≤ R) {a b τ : ℝ} (ha : 10368 ≤ a) (hba : b ≤ 3*a)
    (hτ : 0 < τ) (hτ₁ : τ ≤ Real.exp (-1)) :
    (b*winR R τ-a*winR R τ)*(4*Real.exp (-(a*(winR R τ)^2/1728))) ≤ 27648*τ^3 := by
  have h := size_exp_small (c := 1/1728) (by norm_num) hR 1 (a := a) (by linarith) hτ hτ₁
  have hH : 0 ≤ winR R τ := by unfold winR; positivity
  have he : 1/1728*a*(winR R τ)^2 = a*(winR R τ)^2/1728 := by ring
  rw [he,pow_one] at h
  norm_num at h
  calc
    _ ≤ 2*(a*winR R τ)*(4*Real.exp (-(a*(winR R τ)^2/1728))) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = 8*(a*winR R τ*Real.exp (-(a*(winR R τ)^2/1728))) := by ring
    _ ≤ 27648*τ^3 := by linarith

end WindowHomogeneous
