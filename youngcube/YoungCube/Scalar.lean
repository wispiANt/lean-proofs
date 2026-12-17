module
public import YoungCube.Peak
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real
open scoped ENNReal
namespace YoungCube

private theorem large {p q : ℝ≥0∞} {K : ℝ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hK : 1 ≤ K) (h : peak p ≤ K * flat q) : Scalar p q K := by
  intro a b c e ha hb hc he
  have hn := pair_nn p ha hb
  have ht := axis_bound hp ha hb
  have h₁ := ht.trans (mul_le_mul_of_nonneg_right h hn)
  have h₂ := pair_large hq hc he
  calc
    _ ≤ outSq a b 1 1 * ((c^2+e^2)/2) := by
      unfold outSq
      nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (c-e))]
    _ ≤ K * flat q * pairSq p a b * ((c^2+e^2)/2) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = K * (pairSq p a b * (flat q * ((c^2+e^2)/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hn) (by linarith)

theorem scalar_one {q : ℝ≥0∞} {K : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2)
    (hK : 1 ≤ K) : Scalar 1 q K := by
  intro a b c e ha hb hc he
  rw [pair_one]
  apply le_trans _ (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (pair_nn q hc he)) hK)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pair_small hq hq2 hc he) (sq_nonneg _))
  unfold outSq
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (c-e)),
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg c) (sq_nonneg e))]

private theorem ordered {p q : ℝ≥0∞} {K t u : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hq : 1 < q) (hq2 : q ≤ 2) (hK : 1 ≤ K) (h : peak p ≤ K * flat q)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hle : cosh u ≤ cosh t) :
    4 * cosh t * cosh u + 2 ≤ K * (D p.toReal t * D q.toReal u) := by
  obtain ⟨-, h₁, h₂⟩ := small_real hp hp2
  obtain ⟨-, h₃, h₄⟩ := small_real hq hq2
  apply reduce_axis (by linarith) h₂ (by linarith) h₄ ht hu hle hK
  intro v hv
  simp only [peak, ite_eq_right hp.ne', ite_eq_left hp2] at h
  rw [show D q.toReal 0 = flat q by simp [D, flat]]
  exact (axis_le h₁ h₂ hv).trans ((mul_le_mul_of_nonneg_right h (Dpos _ _).le).trans_eq (by ring))

theorem scalar_upper {p q : ℝ≥0∞} {K : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hK : 1 ≤ K)
    (h : peak p ≤ K * flat q) (h' : peak q ≤ K * flat p) : Scalar p q K := by
  rcases le_total 2 q with hq2|hq2
  · exact large hp hq2 hK h
  rcases le_total 2 p with hp2|hp2
  · exact swap_scalar (large hq hp2 hK h')
  rcases eq_or_lt_of_le hp with h₁|h₁
  · subst p; exact scalar_one hq hq2 hK
  rcases eq_or_lt_of_le hq with h₂|h₂
  · subst q; exact swap_scalar (scalar_one hp hp2 hK)
  intro a b c e ha hb hc he
  unfold outSq
  by_cases hz : a*b*c*e = 0
  · rw [show 2*a*b*c*e = 2*(a*b*c*e) by ring, hz, mul_zero, add_zero]
    exact (mul_le_mul (pair_small hp hp2 ha hb) (pair_small hq hq2 hc he)
      (by positivity) (pair_nn p ha hb)).trans
      (le_mul_of_one_le_left (mul_nonneg (pair_nn p ha hb) (pair_nn q hc he)) hK)
  simp only [mul_eq_zero, not_or] at hz
  obtain ⟨t, ht, hx, hn⟩ := coords h₁ hp2 (ha.lt_of_ne (Ne.symm hz.1.1.1)) (hb.lt_of_ne (Ne.symm hz.1.1.2))
  obtain ⟨u, hu, hy, hm⟩ := coords h₂ hq2 (hc.lt_of_ne (Ne.symm hz.1.2)) (he.lt_of_ne (Ne.symm hz.2))
  rw [hx, hy, hn, hm]
  rcases le_total (cosh u) (cosh t) with hl|hl
  · linear_combination a*b*c*e * ordered h₁ hp2 h₂ hq2 hK h ht hu hl
  · linear_combination a*b*c*e * ordered h₂ hq2 h₁ hp2 hK h' hu ht hl

end YoungCube
