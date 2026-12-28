module

public import Joined.SparseActualNormalization

@[expose] public section

/-! Uniform allowances for the tails outside the central expansion. -/

noncomputable section

namespace Diffuse

theorem split_gaussian_omission_allowance (u c a T : ℝ) (hu : 1 ≤ u)
    (hc : 0 < c) (ha : 0 ≤ a ∧ a ≤ c*u/2) (hT : c*u ≤ T) :
    4*Real.exp (-((T^2-a^2)/4)) ≤ (32/c^2)/u := by
  have hp : 0 ≤ c*u := by positivity
  have hTa := pow_le_pow_left₀ hp hT 2
  have ha' := pow_le_pow_left₀ ha.1 ha.2 2
  have h := Real.exp_le_exp.mpr (show -((T^2-a^2)/4) ≤ -(c^2/8*u^2) by
    nlinarith only [hTa,ha',sq_nonneg (c*u)])
  have hr := exp_neg_sq_le_inv (c^2/8) u (by positivity) hu
  refine (mul_le_mul_of_nonneg_left (h.trans hr) (by norm_num)).trans_eq ?_
  ring

/-- After division by the Gaussian-scaled reference atom, the omitted
actual probability is still of relative order inverse square root. -/
theorem split_actual_omission_allowance (p Z σ c a u R : ℝ)
    (hu : 1 ≤ u) (hσ : 0 < σ ∧ σ ≤ u) (hZ : 0 < Z) (hc : 0 < c)
    (ha : 0 ≤ a ∧ a ≤ c*u/4) (hp : 1/2 ≤ p*Z*σ)
    (hR : 0 ≤ R ∧ R ≤ 2*Real.exp (-(c^2*u^2/8))) :
    let V := p*Real.exp (-(a^2/2))
    0 < V ∧ R/V ≤ (64*Z/c^2)/u := by
  intro V
  have hp₀ : 0 < p := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hZ.le) hσ.1.le
    linarith
  have hV : 0 < V := mul_pos hp₀ (Real.exp_pos _)
  refine ⟨hV,?_⟩
  have hu₀ : 0 < u := by linarith
  have hp' : 1/2 ≤ p*Z*u :=
    hp.trans (mul_le_mul_of_nonneg_left hσ.2 (by positivity))
  have hpinv : p⁻¹ ≤ 2*Z*u := by
    rw [← one_div]
    apply (div_le_iff₀ hp₀).mpr
    linarith only [hp', show 2*Z*u*p = 2*(p*Z*u) by ring]
  have he : Real.exp (-(c^2*u^2/8)) * Real.exp (a^2/2) ≤ Real.exp (-(c^2/16*u^2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha' := pow_le_pow_left₀ ha.1 ha.2 2
    nlinarith only [ha',sq_nonneg (c*u)]
  have hx : 0 < c^2/16*u^2 := by positivity
  have hdecay : Real.exp (-(c^2/16*u^2)) ≤ 16/(c^2*u^2) := by
    rw [Real.exp_neg,← one_div]
    have he₁ : c^2/16*u^2 ≤ Real.exp (c^2/16*u^2) :=
      (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
    refine (one_div_le_one_div_of_le hx he₁).trans_eq ?_
    ring
  calc
    R/V ≤ (2*Real.exp (-(c^2*u^2/8)))/V := div_le_div_of_nonneg_right hR.2 hV.le
    _ = 2*p⁻¹*(Real.exp (-(c^2*u^2/8))*Real.exp (a^2/2)) := by
      dsimp [V]
      rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_neg]
      ring
    _ ≤ (4*Z*u)*Real.exp (-(c^2/16*u^2)) := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hpinv (by norm_num : (0 : ℝ) ≤ 2))
        he (by positivity) (by positivity)
      convert h using 2
      ring
    _ ≤ (4*Z*u)*(16/(c^2*u^2)) := mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = _ := by field_simp [hc.ne',hu₀.ne']; norm_num

end Diffuse
