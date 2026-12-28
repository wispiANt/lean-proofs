module

public import FixedProof.Compose.ScoreComparison

@[expose] public section

open Finset

namespace Last

set_option maxHeartbeats 650000 in
/-- The score replacement under the uniform designation law uses
the same width-dependent bound as the capped comparison. -/
theorem zero_tilt_score_errors {n m : ℕ} {c : Fin n → ℝ} {A S h z : ℝ}
    (A1 : 1 ≤ A) (S0 : 0 ≤ S) (h0 : 0 ≤ h) (m0 : 0 < m)
    (z0 : 0 ≤ z) (norm : normSq c ≤ A * S ^ 2)
    (hs : h * S ^ 2 ≤ 1) (sp : S / √(m : ℝ) ≤ z) :
    ∃ W : ℝ, W = 1000 * A + (1 + 1024 * ((2 : ℝ) + ((16 : ℕ).factorial : ℝ)) * Real.exp 4) * A ∧
      0 ≤ designationGap m A (A * h) 1 (fun _ => 0) c ∧
      designationGap m A (A * h) 1 (fun _ => 0) c ≤
        (W * (1 + h * S ^ 2) / √(m : ℝ)) ^ 4 ∧
      0 ≤ scoreEight m c ∧ scoreEight m c ≤ (W * z) ^ 8 := by
  let K := 1024 * ((2 : ℝ) + ((16 : ℕ).factorial : ℝ)) * Real.exp 4
  let W := 1000 * A + (1 + K) * A
  let P := √(m : ℝ)
  let B := 1 + h * S ^ 2
  have A0 : 0 < A := by linarith
  have P0 : 0 < P := Real.sqrt_pos.mpr (by exact_mod_cast m0)
  have P2 : P ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have W0 : 0 ≤ W := by dsimp [W]; positivity
  have B1 : 1 ≤ B := by dsimp [B]; nlinarith only [mul_nonneg h0 (sq_nonneg S)]
  have n0 : 0 ≤ normSq c := by unfold normSq; positivity
  refine ⟨W, rfl, ?_, ?_, ?_, ?_⟩
  · unfold designationGap side4Bounded
    positivity
  · have norm' := (div_le_div_of_nonneg_right norm (sq_nonneg A))
    have sh : 3 * (A * h) * (normSq c / A ^ 2) ≤ 3 := by
      have aux := mul_le_mul_of_nonneg_left norm' (show 0 ≤ 3 * (A * h) by positivity)
      have eq : 3 * (A * h) * (A * S ^ 2 / A ^ 2) = 3 * (h * S ^ 2) := by field_simp [A0.ne']
      rw [eq] at aux
      linarith only [aux, hs]
    have sq : √(3 * (A * h) * (normSq c / A ^ 2)) ≤ 2 :=
      (Real.sqrt_le_left (by norm_num)).mpr (sh.trans (by norm_num))
    have root : A * (1 + √(3 * (A * h) * (normSq c / A ^ 2))) ≤ 3 * A := by
      nlinarith only [mul_le_mul_of_nonneg_left sq A0.le]
    have step := pow_le_pow_left₀ (show 0 ≤ A * (1 + √(3 * (A * h) * (normSq c / A ^ 2))) by positivity) root 4
    have q : 16 * (7776 * (3 * A) ^ 4) ≤ (W * B) ^ 4 := by
      have z : 1000 * A ≤ W * B := by
        have l : 1000 * A ≤ W := by dsimp [W]; nlinarith only [mul_nonneg (show 0 ≤ 1 + K by linarith) A0.le]
        exact l.trans (le_mul_of_one_le_right W0 B1)
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 1000 * A) z 4)
      nlinarith only [pow_nonneg A0.le 4]
    unfold designationGap side4Bounded
    simp only [normSq, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero,
      Real.sqrt_zero, add_zero, min_self, mul_one, mul_zero, zero_pow (by decide : (4 : ℕ) ≠ 0)]
    change 16 * _ / (m : ℝ) ^ 2 ≤ (W * B / P) ^ 4
    rw [← P2, show (P ^ 2) ^ 2 = P ^ 4 by ring, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step (by norm_num)) (by norm_num)).trans q
  · unfold scoreEight
    positivity
  · have u : normSq c / (m : ℝ) ≤ (A * z) ^ 2 := by
      rw [← P2]
      calc
        _ ≤ (A * S) ^ 2 / P ^ 2 := div_le_div_of_nonneg_right
          (norm.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr A1) (show 0 ≤ A * S ^ 2 by positivity)])) (sq_nonneg P)
        _ = (A * (S / P)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left sp A0.le) 2
    have Kpow : K ≤ (1 + K) ^ 8 := (by linarith only [K0] : K ≤ 1 + K).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1 + K by linarith only [K0]) (by norm_num : (1 : ℕ) ≤ 8))
    have w : (1 + K) * A ≤ W := by dsimp [W]; linarith only [A0]
    calc
      scoreEight m c = K * (normSq c / m) ^ 4 := by norm_num [scoreEight, K, mul_assoc]
      _ ≤ K * ((A * z) ^ 2) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg n0 (Nat.cast_nonneg _)) u 4) K0
      _ ≤ (1 + K) ^ 8 * ((A * z) ^ 2) ^ 4 := mul_le_mul_of_nonneg_right Kpow (by positivity)
      _ = ((1 + K) * A * z) ^ 8 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right w z0) 8

end Last
