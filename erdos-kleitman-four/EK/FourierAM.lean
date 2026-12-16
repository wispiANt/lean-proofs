module

public import Mathlib.Tactic
public import Mathlib.Analysis.MeanInequalities

@[expose] public section


open Finset
noncomputable section
namespace EK.Fourier

variable {α : Type*} [Fintype α] {n : ℕ} {r : ℝ}

/-- AM-GM on squared moduli. Rounding the exponent down is valid because
    each factor is bounded by one. -/
lemma product_bound (hn : Fintype.card α = n) (hn0 : 0 < n) (f : α → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∏ i, f i‖ ≤ ((∑ i, ‖f i‖^2) / n)^(n/2) := by
  have hp := Real.geom_mean_le_arith_mean univ (fun _ : α => 1) (fun i => ‖f i‖^2)
    (by intros; norm_num) (by simp [hn,hn0]) (by intros; positivity)
  simp only [sum_const,card_univ,hn,nsmul_eq_mul,mul_one,Real.rpow_one,one_mul] at hp
  have hv : (∑ i, ‖f i‖^2) / (n:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    refine le_trans (b := ∑ _i : α, (1:ℝ)) (sum_le_sum fun i _ => ?_) (by simp [hn])
    exact pow_le_one₀ (norm_nonneg _) (hf i)
  have hn' : 0 ≤ ∏ i, ‖f i‖^2 := by positivity
  have h := pow_le_pow_left₀ (by positivity) hp n
  rw [Real.rpow_inv_natCast_pow hn' hn0.ne', prod_pow, ← norm_prod] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul]
  exact h.trans (pow_le_pow_of_le_one (by positivity) hv (by omega))

def factor (r : ℝ) (z x : ℂ) : ℂ := (r:ℂ) * (z*x) + ↑(1-r : ℝ)

lemma factor_bound (hr : 0 < r) (hr1 : r < 1) {z x : ℂ}
    (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) : ‖factor r z x‖ ≤ 1 := by
  unfold factor
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,hx,hz,Complex.norm_of_nonneg hr.le,
    Complex.norm_of_nonneg (sub_nonneg.mpr hr1.le)]
  linarith

lemma factor_sq (hr : 0 < r) (hr1 : r < 1) {z x : ℂ}
    (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) :
    ‖factor r z x‖^2 = (z * ((2*r*(1-r) : ℝ) * x)).re + (1-2*r*(1-r)) := by
  rw [factor, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    norm_mul,norm_mul,hx,hz,Complex.norm_of_nonneg hr.le,
    Complex.norm_of_nonneg (sub_nonneg.mpr hr1.le)]
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_im]
  ring

lemma product_point (hn : Fintype.card α = n) (hn0 : 0 < n) (hr : 0 < r) (hr1 : r < 1)
    (x : α → ℂ) (hx : ∀ i, ‖x i‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∏ i, factor r z (x i)‖ ≤
    ((z * ((2*r*(1-r) : ℝ) * ((∑ i, x i) / n))).re + (1-2*r*(1-r)))^(n/2) := by
  refine (product_bound hn hn0 _ (fun i => factor_bound hr hr1 hz (hx i))).trans_eq ?_
  congr 1
  simp_rw [fun i => factor_sq hr hr1 hz (hx i)]
  rw [sum_add_distrib, sum_const, card_univ, hn, nsmul_eq_mul,
    ← Complex.re_sum, ← mul_sum, ← mul_sum, add_div, mul_div_cancel_left₀ _ (by positivity),
    mul_div_assoc', mul_div_assoc', ← Complex.ofReal_natCast, Complex.div_ofReal_re]

end EK.Fourier
