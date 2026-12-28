module

public import FixedProof.Locate.PerDesign

@[expose] public section

/-!
# Theorem 56: the regime `t^64 ≤ w` in numbers, `θ = 1/√w`
-/

namespace Locate

lemma regime_nums {t w : ℝ} (t2 : 2 ≤ t) (h : t ^ 64 ≤ w) :
    t ^ 32 * (1 / √w) ≤ 1 ∧ (t * (1 / √w)) ^ 2 ≤ 1 / √w ∧ pw (t * (1 / √w)) ≤ 1 / √w ∧
    (1 + Real.log w) ^ 2 * (t * (1 / √w)) ^ 2 ≤ 1 / √w ∧ t * (1 / √w) ≤ 1 / t ∧ 1 ≤ w := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have w1 : 1 ≤ w := le_trans (one_le_pow₀ t1) h
  have w0 : 0 < w := by linarith
  set q4 := √(√w) with hq4
  set q8 := √q4 with hq8
  have s0 : 0 < √w := Real.sqrt_pos.2 w0
  have q40 : 0 < q4 := Real.sqrt_pos.2 s0
  have q80 : 0 < q8 := Real.sqrt_pos.2 q40
  have e4 : q4 ^ 2 = √w := Real.sq_sqrt s0.le
  have e8 : q8 ^ 2 = q4 := Real.sq_sqrt q40.le
  have ew : √w ^ 2 = w := Real.sq_sqrt w0.le
  have hw8 : q8 ^ 8 = w := by
    rw [show (8 : ℕ) = 2 * 2 * 2 by rfl, pow_mul, pow_mul, e8, e4, ew]
  have hw4 : w = q4 ^ 4 := by rw [← ew, ← e4]; ring
  have tq8 : t ^ 8 ≤ q8 := by
    have : (t ^ 8) ^ 8 ≤ q8 ^ 8 := by rw [hw8, ← pow_mul]; exact h
    exact le_of_pow_le_pow_left₀ (by norm_num) q80.le this
  have tq4 : t ^ 16 ≤ q4 := by rw [← e8, show t ^ 16 = (t ^ 8) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) tq8 2
  have ts : t ^ 16 ≤ √w := by
    rw [← e4]; exact tq4.trans (by nlinarith [le_trans (one_le_pow₀ t1) tq4])
  have ts32 : t ^ 32 ≤ √w := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ t ^ 32)]; exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h)
  have θ0 : 0 < 1 / √w := by positivity
  have hz : t * (1 / √w) ≤ 1 / t := by
    rw [mul_one_div, div_le_div_iff₀ s0 t0]
    nlinarith [pow_le_pow_right₀ t1 (by norm_num : 2 ≤ 32)]
  have hz2 : (t * (1 / √w)) ^ 2 ≤ 1 / √w := by
    rw [mul_pow, div_pow, one_pow, ew, mul_one_div, div_le_div_iff₀ w0 s0]
    have : t ^ 2 ≤ √w := le_trans (pow_le_pow_right₀ t1 (by norm_num)) ts
    have := mul_le_mul_of_nonneg_right this s0.le
    nlinarith
  refine ⟨by rw [mul_one_div, div_le_one s0]; exact ts32, hz2, ?_, ?_, hz, w1⟩
  · -- pw z ≤ θ ⇔ z³ ≤ θ²
    have z0 : 0 ≤ t * (1 / √w) := by positivity
    have hp := pw_sq z0
    have h3 : (t * (1 / √w)) ^ 3 ≤ (1 / √w) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, one_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : t ^ 3 ≤ √w := le_trans (pow_le_pow_right₀ t1 (by norm_num)) ts
      nlinarith [pow_pos s0 2]
    exact (pow_le_pow_iff_left₀ (pw_nonneg z0) θ0.le (by norm_num : (2 : ℕ) ≠ 0)).1 (by rw [hp]; exact h3)
  · -- log w ≤ 16 q8
    have hl : Real.log w = 8 * Real.log q8 := by rw [← hw8, Real.log_pow]; push_cast; ring
    have hl8 : Real.log q8 ≤ q8 := (Real.log_le_sub_one_of_pos q80).trans (by linarith)
    have hq81 : 1 ≤ q8 := le_trans (one_le_pow₀ t1) tq8
    have hL : 1 + Real.log w ≤ 17 * q8 := by linarith
    have hL0 : 0 ≤ 1 + Real.log w := by have := Real.log_nonneg w1; linarith
    have e1 : (1 + Real.log w) ^ 2 * (t * (1 / √w)) ^ 2 ≤ (17 * q8) ^ 2 * (t ^ 2 / w) := by
      rw [mul_pow, div_pow, one_pow, ew, mul_one_div]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hL 2) (by positivity)
    refine e1.trans ?_
    have hs4 : √w = q4 ^ 2 := e4.symm
    rw [hs4, hw4, mul_pow, e8]
    rw [show (17 : ℝ) ^ 2 * q4 * (t ^ 2 / q4 ^ 4) = 289 * t ^ 2 / q4 ^ 3 by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 289 * t ^ 2 ≤ q4 := by
      have a : (2 : ℝ) ^ 14 ≤ t ^ 14 := pow_le_pow_left₀ (by norm_num) t2 14
      calc 289 * t ^ 2 ≤ t ^ 14 * t ^ 2 := by nlinarith [pow_pos t0 2]
        _ = t ^ 16 := by ring
        _ ≤ q4 := tq4
    nlinarith [pow_pos q40 2]

end Locate
