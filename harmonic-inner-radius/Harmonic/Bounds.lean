module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Harmonic

/-- Retain the denominator for use at arbitrary radii. -/
theorem cancel_level {ρ r M L : ℝ} (hp : 0 < ρ) (hp1 : ρ < 1)
    (hr : 0 < 1 - r^2)
    (h : 3/2 * M^2 * (ρ^2 / (1 - ρ^2))^2 ≤ ρ^2 * (L / (1 - r^2)^2)) :
    3/2 * M^2 * ρ^2 * (1 - r^2)^2 / (1 - ρ^2)^2 ≤ L := by
  have hd : 0 < 1 - ρ^2 := by nlinarith
  field_simp at h ⊢
  linarith

theorem quartic {M L : ℝ} (hp : 7*M/20 < 1)
    (hm : 0 ≤ M)
    (h : 3/2 * M^2 * (7*M/20)^2 * (1 - (1/2)^2)^2 / (1 - (7*M/20)^2)^2 ≤ L) :
    1323/12800 * M^4 ≤ L := by
  have hd : 0 < 1 - (7*M/20)^2 := by nlinarith
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  have he : (1 - (7*M/20)^2)^2 ≤ 1 := by nlinarith [sq_nonneg (7*M/20)]
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ M^4 by positivity)]

theorem small_M {M L : ℝ} (hl : L ≤ 1/1000)
    (hq : 1323/12800 * M^4 ≤ L) : M < 63/200 := by
  by_contra! h
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 63/200) h 4]

theorem small_A {A M L : ℝ} (hl : L ≤ 1/1000) (hm : 0 ≤ M)
    (hq : 1323/12800 * M^4 ≤ L) (ha : A^2 ≤ 1 + (L + M^2)/2) :
    A ≤ 103/100 := by
  nlinarith [small_M hl hq]

/-- The pointwise shear estimate, before taking a supremum. -/
theorem shear_lt {A M L x : ℝ} (hl : L ≤ 1/1000) (hm : 0 ≤ M)
    (hq : 1323/12800 * M^4 ≤ L) (ha : A^2 ≤ 1 + (L + M^2)/2)
    (hx : 0 ≤ x) :
    L + 3/2 * M^2 + M * (26/5 * (1 - 4*x^2/9) + 2*A*x) < 1933/1000 := by
  have hb : 26/5 * (1 - 4*x^2/9) + 2*A*x ≤ 26/5 + (103/100)^2/(104/45) := by
    nlinarith [mul_le_mul_of_nonneg_right (small_A hl hm hq ha) hx,
      sq_nonneg (104/45*x - 103/100)]
  nlinarith [mul_le_mul_of_nonneg_left hb hm, small_M hl hq]

/-- Exact maximum of the limiting quadratic-example profile. -/
theorem profile {x : ℝ} (hx : x ≤ 1) :
    3/2 * x * (1-x)^2 ≤ 2/9 := by
  nlinarith [mul_nonneg (show 0 ≤ 4 - 3*x by linarith) (sq_nonneg (3*x-1))]

end Harmonic
