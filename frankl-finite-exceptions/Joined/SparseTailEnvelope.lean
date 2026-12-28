module

public import Joined.SparseTailComparison

@[expose] public section

/-! Relative upper and lower tails after accounting for the omitted atoms. -/

namespace Diffuse

private theorem exp_neg_two_le_one_sub (v : ℝ) (h₀ : 0 ≤ v) (h₁ : v ≤ 1/2) :
    Real.exp (-(2*v)) ≤ 1-v := by
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*v))
    (show 0 ≤ 1-v by linarith)
  nlinarith [mul_nonneg h₀ (show 0 ≤ 1-2*v by linarith)]

/-- Multiplicative tail envelope once the core comparison and both
omitted-tail allowances are known. -/
theorem split_relative_tail_envelope (G A u v w P R : ℝ) (hG : 0 ≤ G)
    (hv : 0 ≤ u+v) (hsmall : u+v ≤ 1/2)
    (hlo : Real.exp (-A) * (1-u-v) * G ≤ P)
    (hhi : P ≤ Real.exp A * (1+u) * G)
    (hR₀ : 0 ≤ R) (hR : R ≤ Real.exp A * w * G) :
    Real.exp (-(A+2*(u+v))) * G ≤ P+R ∧
      P+R ≤ Real.exp (A+u+w) * G := by
  constructor
  · refine le_trans ?_ (hlo.trans (le_add_of_nonneg_right hR₀))
    rw [neg_add, Real.exp_add, mul_assoc (Real.exp (-A))]
    have h := mul_le_mul_of_nonneg_right (exp_neg_two_le_one_sub (u+v) hv hsmall) hG
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-A))
    simpa only [mul_assoc, sub_add_eq_sub_sub] using hh
  · have hp := add_le_add hhi hR
    have he : Real.exp A * (1+u)*G + Real.exp A*w*G = Real.exp A*(1+(u+w))*G := by ring
    rw [he] at hp
    refine hp.trans ?_
    rw [show A+u+w = A+(u+w) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u+w)]) (Real.exp_nonneg _)) hG

end Diffuse
