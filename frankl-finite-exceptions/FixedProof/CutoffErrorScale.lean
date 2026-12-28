module

public import FixedProof.Last.WeightB

@[expose] public section

namespace Last

/-- The in-window covariance error in units of the transition width. -/
theorem in_window_error_scale {P S h I O D κ : ℝ} (hP : 0 < P)
    (hS : 1 ≤ S) (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (hI : 0 ≤ I) (hO : 0 ≤ O) (hinv : I + O ≤ 3 / P ^ 2)
    (hscale : S * (h + 1 / P) ≤ κ) (hwidth : S / P ≤ κ) :
    D * (S * (h + 1 / P)) + √((I + O) * S) ≤ (D + 2) * κ := by
  have sqrtBound : √((I + O) * S) ≤ 2 * (S / P) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < P ^ 2)]
    have hinv' := (le_div_iff₀ (by positivity : 0 < P ^ 2)).mp hinv
    calc
        (I + O) * S * P ^ 2 = (I + O) * P ^ 2 * S := by ring
        _ ≤ 3 * S := mul_le_mul_of_nonneg_right hinv' (by positivity)
        _ ≤ 2 ^ 2 * S ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ S by linarith) (sub_nonneg.mpr hS)]
  have drift := mul_le_mul_of_nonneg_left hscale hD
  linarith only [drift, sqrtBound, hwidth, show 2 * (S / P) ≤ 2 * κ by linarith]

/-- A fourth-power layer-tail bound pays for normalizing the exterior
covariance by the central rank atom. -/
theorem outer_window_error_scale {P S y W B c C : ℝ} (hP : 0 < P)
    (hS : 0 < S) (hB : 0 < B) (hc : 0 < c) (hC : 0 ≤ C)
    (hy : P / B ≤ y) (hW : c / P ≤ W) :
    √(2 * C * (y + S) / ((1 + y / S) ^ 4 * W)) ≤
      √(2 * C * B ^ 3 / c) * S * (S / P) := by
  have y0 : 0 < y := (div_pos hP hB).trans_le hy
  have W0 : 0 < W := (div_pos hc hP).trans_le hW
  have sum0 : 0 < y + S := add_pos y0 hS
  have shape : 1 + y / S = (y + S) / S := by field_simp; ring
  have volume : c * P ^ 2 ≤ W * (y + S) ^ 3 * B ^ 3 := by
    have radius : P ≤ (y + S) * B := by
      have h := (div_le_iff₀ hB).mp hy
      nlinarith only [h, mul_nonneg hS.le hB.le]
    have atom := (div_le_iff₀ hP).mp hW
    have cube := pow_le_pow_left₀ hP.le radius 3
    rw [mul_pow] at cube
    have h := mul_le_mul_of_nonneg_left cube W0.le
    have h' := mul_le_mul_of_nonneg_right atom (sq_nonneg P)
    exact h'.trans (by convert h using 1 <;> ring)
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, shape, div_pow]
  calc
    _ = (2 * C * S ^ 4) / (W * (y + S) ^ 3) := by field_simp
    _ ≤ (2 * C * B ^ 3 / c * S ^ 2) * (S ^ 2 / P ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have hx := (le_div_iff₀ (by positivity : 0 < c * P ^ 2)).mpr (show
          1 * (c * P ^ 2) ≤ W * (y + S) ^ 3 * B ^ 3 by simpa using volume)
      have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * C * S ^ 4 by positivity)
      convert h using 1 <;> field_simp

end Last
