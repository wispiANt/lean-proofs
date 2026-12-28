module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Last

set_option maxHeartbeats 950000 in
/-- Bound the two score-comparison terms and the linear-shift error
on the scale 1 + h S². The fourth-root designation error uses the
width-dependent factor B/P. -/
theorem score_comparison_budget {r A C h S P z V U J G E D : ℝ}
    (r0 : 0 ≤ r) (A1 : 1 ≤ A) (C0 : 0 ≤ C) (h0 : 0 ≤ h)
    (S0 : 0 ≤ S) (P0 : 0 < P) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hV : V ≤ (A * (h * S)) ^ 2)
    (U0 : 0 ≤ U) (hU : U ≤ (A * S) ^ 4)
    (J0 : 0 ≤ J) (hJ : J ≤ (A * z) ^ 8)
    (G0 : 0 ≤ G) (E0 : 0 ≤ E) (hE : E ≤ (z * S) ^ 2) :
    let B := 1 + h * S ^ 2
    let b := B / P
    S / P ≤ z → b ≤ z → G ≤ (A * b) ^ 4 → D ≤ z * B →
    r * (√(√(1 + V) * √U) * √(C ^ 2 * (2 * G + 8 * (√(√(1 + V) * √J) * √G))) +
      √V * √(2 * E + 2 * C ^ 2 * (√U * √J))) + D ≤
        (r * (12 * C * A ^ 3 + 2 * A * (1 + C * A ^ 3)) + 1) * (z * B) := by
  intro B b ρ small hG hD
  have A0 : 0 ≤ A := by linarith
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have b0 : 0 ≤ b := div_nonneg B0 P0.le
  have v : √(1 + V) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hV1])
  have u : √U ≤ (A * S) ^ 2 := (Real.sqrt_le_left (by positivity)).mpr
    (hU.trans_eq (by ring))
  have j : √J ≤ (A * z) ^ 4 := (Real.sqrt_le_left (by positivity)).mpr
    (hJ.trans_eq (by ring))
  have g : √G ≤ (A * b) ^ 2 := (Real.sqrt_le_left (by positivity)).mpr
    (hG.trans_eq (by ring))
  have Vb : √V ≤ A * (h * S) := (Real.sqrt_le_left (by positivity)).mpr hV
  have su : √(√(1 + V) * √U) ≤ 2 * (A * S) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact (mul_le_mul v u (Real.sqrt_nonneg _) (by norm_num)).trans (by nlinarith only [sq_nonneg (A * S)])
  have sj : √(√(1 + V) * √J) ≤ 2 * (A * z) ^ 2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    exact (mul_le_mul v j (Real.sqrt_nonneg _) (by norm_num)).trans (by nlinarith only [pow_nonneg (show 0 ≤ A * z by positivity) 4])
  have sg : √(C ^ 2 * (2 * G + 8 * (√(√(1 + V) * √J) * √G))) ≤
      6 * C * A ^ 2 * (b * z) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have cb : b ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ b0 small 2
    have bg : (A * b) ^ 4 ≤ (A ^ 2 * (b * z)) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left cb (show 0 ≤ A ^ 4 * b ^ 2 by positivity)]
    have sgg := mul_le_mul sj g (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2 * (A * z) ^ 2)
    have mono := add_le_add (mul_le_mul_of_nonneg_left (hG.trans bg) (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left sgg (by norm_num : (0 : ℝ) ≤ 8))
    nlinarith only [mul_le_mul_of_nonneg_left mono (sq_nonneg C), sq_nonneg (C * A ^ 2 * (b * z))]
  have se : √(2 * E + 2 * C ^ 2 * (√U * √J)) ≤ 2 * S * (z + C * A ^ 3 * z ^ 2) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have uj := mul_le_mul u j (Real.sqrt_nonneg _) (sq_nonneg (A * S))
    have h := add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left uj (show 0 ≤ 2 * C ^ 2 by positivity))
    nlinarith only [h, mul_nonneg (show 0 ≤ C * A ^ 3 by positivity) (pow_nonneg z0 3),
      mul_nonneg (show 0 ≤ C * A ^ 3 * z ^ 3 by positivity) (sq_nonneg S),
      sq_nonneg (S * z), sq_nonneg (S * C * A ^ 3 * z ^ 2)]
  have p : S * b ≤ z * B := by
    have eq : S * b = (S / P) * B := by dsimp [b]; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right ρ B0
  have large :
      √(√(1 + V) * √U) * √(C ^ 2 * (2 * G + 8 * (√(√(1 + V) * √J) * √G))) ≤
        12 * C * A ^ 3 * (z * B) := by
    have aux := mul_le_mul su sg (Real.sqrt_nonneg _) (show 0 ≤ 2 * (A * S) by positivity)
    have small := mul_le_of_le_one_right (show 0 ≤ S * b by positivity) z1
    have p' : S * b * z ≤ z * B := small.trans p
    nlinarith only [aux, mul_le_mul_of_nonneg_left p' (show 0 ≤ 12 * C * A ^ 3 by positivity)]
  have other : √V * √(2 * E + 2 * C ^ 2 * (√U * √J)) ≤
      2 * A * (1 + C * A ^ 3) * (z * B) := by
    have aux := mul_le_mul Vb se (Real.sqrt_nonneg _) (show 0 ≤ A * (h * S) by positivity)
    have zz : z ^ 2 ≤ z := by nlinarith only [mul_le_of_le_one_left z0 z1]
    have f : z + C * A ^ 3 * z ^ 2 ≤ (1 + C * A ^ 3) * z := by
      nlinarith only [mul_le_mul_of_nonneg_left zz (show 0 ≤ C * A ^ 3 by positivity)]
    have F := mul_le_mul_of_nonneg_left f (show 0 ≤ 2 * A * (h * S ^ 2) by positivity)
    have P : h * S ^ 2 ≤ B := by dsimp [B]; linarith
    have R := mul_le_mul_of_nonneg_left P (show 0 ≤ 2 * A * (1 + C * A ^ 3) * z by positivity)
    nlinarith only [aux, F, R]
  have all := add_le_add (mul_le_mul_of_nonneg_left (add_le_add large other) r0) hD
  exact all.trans_eq (by ring)

end Last
