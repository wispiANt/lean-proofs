module

public import FixedProof.Definitions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Curved

/-- The difference of the side means times the norm of the centred block
indicator equals the correlation with the negative normalized indicator. -/
theorem normalizer {m N A : ℝ} (hm : 0 < m) (hN : 0 < N) :
    (-A / N - A / m) * √(m * N / (m + N)) =
      -A / √(m * N / (m + N)) := by
  let V := √(m * N / (m + N))
  have hV : 0 < V := Real.sqrt_pos.mpr (by positivity)
  have hsq : V ^ 2 = m * N / (m + N) := Real.sq_sqrt (by positivity)
  change (-A / N - A / m) * V = -A / V
  apply (eq_div_iff hV.ne').mpr
  calc
    (-A / N - A / m) * V * V = (-A / N - A / m) * V ^ 2 := by ring
    _ = -A := by
      rw [hsq]
      have hs : m + N ≠ 0 := (add_pos hm hN).ne'
      field_simp
      <;> ring

/-- At a width with the outside side at least half as large as the inside,
a correlation in [1/2, 2] gives two-sided bounds on the scaled normalizer. -/
theorem normalizer_bounds {m N d : ℝ} (hm : 0 < m) (hN : m ≤ 2 * N)
    (hlo : 1 / 2 ≤ d * √(m * N / (m + N)))
    (hhi : d * √(m * N / (m + N)) ≤ 2) :
    1 / 2 ≤ d * √m ∧ d * √m ≤ 4 := by
  have N0 : 0 < N := by linarith
  have sum0 : 0 < m + N := by positivity
  let V := √(m * N / (m + N))
  have V0 : 0 < V := Real.sqrt_pos.mpr (by positivity)
  have hsq : V ^ 2 = m * N / (m + N) := Real.sq_sqrt (by positivity)
  have d0 : 0 ≤ d := by
    by_contra! h
    linarith only [hlo, mul_neg_of_neg_of_pos h V0]
  have hV : V ≤ √m := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ sum0]
    nlinarith only [sq_nonneg m]
  have hP : √m ≤ 2 * V := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hsq]
    rw [show (2 : ℝ) ^ 2 * (m * N / (m + N)) = 4 * (m * N) / (m + N) by ring,
      le_div_iff₀ sum0]
    nlinarith only [mul_le_mul_of_nonneg_left hN hm.le, mul_nonneg hm.le N0.le]
  refine ⟨hlo.trans (mul_le_mul_of_nonneg_left hV d0), ?_⟩
  have h := mul_le_mul_of_nonneg_left hP d0
  change d * V ≤ 2 at hhi
  linarith only [h, hhi]

/-- Uniform bounds for the normalized coefficients given a lower bound on the
location correlation and the max-coordinate bound at the same width scale. -/
theorem score_bound {x μ d τ P K : ℝ} (hP : 0 < P)
    (hd : 1 / 2 ≤ d * P) (hx : |x| ≤ τ / P) (hμ : |μ| ≤ τ / P)
    (hτ : τ ≤ K) : |score x μ d| ≤ 4 * K := by
  have hd0 : 0 < d := by
    by_contra! h
    linarith only [hd, mul_nonpos_of_nonpos_of_nonneg h hP.le]
  have τ0 : 0 ≤ τ := by
    have h := (abs_nonneg x).trans hx
    rwa [le_div_iff₀ hP, zero_mul] at h
  unfold score
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  apply le_of_mul_le_mul_right _ hP
  calc
    |x - μ| * P ≤ (|x| + |μ|) * P :=
      mul_le_mul_of_nonneg_right (by simpa using abs_sub_le x 0 μ) hP.le
    _ ≤ (τ / P + τ / P) * P := by gcongr
    _ = 2 * τ := by field_simp; ring
    _ ≤ 4 * K * (d * P) := by
      have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4 * K by linarith)
      linarith only [h, hτ]
    _ = 4 * K * d * P := by ring

/-- The Gaussian weight comparison in R62 is uniform in the clipping parameter.
The exponent must dominate the fixed exponential loss in the atom bound. -/
theorem r62_weight {lam c B C y z W : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hC : lam + B ≤ C) (hz : |z - y| ≤ 1)
    (hW : c * weight lam z * Real.exp (-B * |z|) ≤ W) :
    c * Real.exp (-(lam / 2 + B)) * weight lam y * Real.exp (-C * |y|) ≤ W := by
  have habs : |z| ≤ |y| + 1 := by
    have h := abs_add_le (z - y) y
    rw [sub_add_cancel] at h
    linarith only [h, hz]
  have hs : z ^ 2 ≤ (|y| + 1) ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) habs 2
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ lam / 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left habs hB
  have h3 := mul_le_mul_of_nonneg_right hC (abs_nonneg y)
  unfold weight at hW ⊢
  calc
    _ = c * Real.exp (-(lam / 2 + B) + (-lam * y ^ 2 / 2) + (-C * |y|)) := by
      rw [Real.exp_add, Real.exp_add, mul_assoc c, mul_assoc c]
    _ ≤ c * Real.exp (-lam * z ^ 2 / 2 + (-B * |z|)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply Real.exp_le_exp.mpr
      have e : (|y| + 1) ^ 2 = y ^ 2 + 2 * |y| + 1 := by
        rw [add_sq, sq_abs]
        ring
      rw [e] at h1
      linarith only [h1, h2, h3]
    _ = c * Real.exp (-lam * z ^ 2 / 2) * Real.exp (-B * |z|) := by
      rw [Real.exp_add, mul_assoc]
    _ ≤ W := hW

end Curved
