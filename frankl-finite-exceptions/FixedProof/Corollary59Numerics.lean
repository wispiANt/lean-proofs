module

public import FixedProof.Compose.ScoreComparison
public import FixedProof.CompositionErrorBudget

@[expose] public section

open Finset

namespace Last

set_option maxHeartbeats 1000000 in
/-- The fourth-root score-replacement error on the scale
(1 + h S²) / √m. -/
theorem designation_gap_cap_bound {n m r : ℕ} {A W S h : ℝ} {c φ : Fin n → ℝ}
    (A1 : 1 ≤ A) (rA : (r : ℝ) ≤ A) (W0 : 0 ≤ W) (WA : W ≤ A)
    (h0 : 0 ≤ h) (S0 : 0 ≤ S) (m0 : 0 < m)
    (cn : √(normSq c) ≤ A * S) (pn : √(normSq φ) ≤ 2 * A * S) :
    designationGap m A (2 * r * h) W φ c ≤
      (1000 * A ^ 3 * ((1 + h * S ^ 2) / √(m : ℝ))) ^ 4 := by
  let B := 1 + h * S ^ 2
  let P := √(m : ℝ)
  have A0 : 0 < A := by linarith
  have B1 : 1 ≤ B := by dsimp [B]; nlinarith only [mul_nonneg h0 (sq_nonneg S)]
  have B0 : 0 ≤ B := by linarith
  have P0 : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast m0)
  have mP : (m : ℝ) = P ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have cnorm : normSq c ≤ (A * S) ^ 2 :=
    (Real.sqrt_le_left (show 0 ≤ A * S by positivity)).mp cn
  have div : normSq c / A ^ 2 ≤ S ^ 2 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    simpa only [mul_pow] using cnorm
  let W₀ := min W (1 + √(normSq φ))
  have w : 0 ≤ W₀ ∧ W₀ ≤ A :=
    ⟨le_min W0 (by positivity), (min_le_left _ _).trans WA⟩
  have sr : √(3 * (2 * (r : ℝ) * h) * W₀ * (normSq c / A ^ 2)) ≤ 3 * A * B := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hrw : (r : ℝ) * W₀ ≤ A * A := mul_le_mul rA w.2 w.1 A0.le
    have q : 6 * ((r : ℝ) * W₀) * h * (normSq c / A ^ 2) ≤ 6 * (A * A) * h * S ^ 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrw (by norm_num)) h0)
        div (by unfold normSq; positivity) (by positivity)
    have g : h * S ^ 2 ≤ B ^ 2 := by
      dsimp [B]
      nlinarith only [sq_nonneg (h * S ^ 2), mul_nonneg h0 (sq_nonneg S)]
    nlinarith only [q, mul_le_mul_of_nonneg_left g (show 0 ≤ 6 * (A * A) by positivity),
      sq_nonneg (A * B)]
  have x :
      A * (1 + √(3 * (2 * (r : ℝ) * h) * W₀ * (normSq c / A ^ 2))) ≤ 8 * A ^ 3 * B := by
    have h := mul_le_mul_of_nonneg_left sr A0.le
    have a : A ≤ A ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr A1) A0.le]
    have b : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ A1 (by norm_num)
    nlinarith only [h, mul_le_mul_of_nonneg_right a B0,
      mul_le_mul_of_nonneg_right b B0, mul_le_mul_of_nonneg_left B1 A0.le]
  have y :
      (2 * (r : ℝ) * h + 2 * r * h) * (√(normSq c) * √(normSq φ)) ≤ 8 * A ^ 3 * B := by
    have z := mul_le_mul cn pn (Real.sqrt_nonneg _) (by positivity : 0 ≤ A * S)
    have b := mul_le_mul_of_nonneg_left z (show 0 ≤ 2 * (r : ℝ) * h + 2 * r * h by positivity)
    have g : h * S ^ 2 ≤ B := by dsimp [B]; linarith
    have h₀ := mul_le_mul rA g (mul_nonneg h0 (sq_nonneg S)) A0.le
    nlinarith only [b, mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 8 * A ^ 2 by positivity)]
  have x0 : 0 ≤ A * (1 + √(3 * (2 * (r : ℝ) * h) * W₀ * (normSq c / A ^ 2))) := by positivity
  have y0 : 0 ≤ (2 * (r : ℝ) * h + 2 * r * h) * (√(normSq c) * √(normSq φ)) := by positivity
  have step := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 x 4) (by norm_num : (0 : ℝ) ≤ 7776))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 y 4) (by norm_num : (0 : ℝ) ≤ 27))
  unfold designationGap side4Bounded
  change 16 * _ / (m : ℝ) ^ 2 ≤ (1000 * A ^ 3 * (B / P)) ^ 4
  rw [mP]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left step (by norm_num))
    (by positivity : 0 ≤ (P ^ 2) ^ 2)).trans ?_
  have numeric :
      16 * (7776 * (8 * A ^ 3 * B) ^ 4 + 27 * (8 * A ^ 3 * B) ^ 4) ≤
        (1000 * A ^ 3 * B) ^ 4 := by
    have k : 16 * (7776 + 27 : ℝ) * 8 ^ 4 ≤ 1000 ^ 4 := by norm_num
    nlinarith only [mul_le_mul_of_nonneg_right k (show 0 ≤ (A ^ 3 * B) ^ 4 by positivity)]
  rw [show (P ^ 2) ^ 2 = P ^ 4 by ring]
  rw [show 1000 * A ^ 3 * (B / P) = (1000 * A ^ 3 * B) / P by ring, div_pow]
  exact div_le_div_of_nonneg_right numeric (by positivity)

end Last
