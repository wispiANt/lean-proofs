module

public import FixedProof.ZeroTiltNumerics
public import FixedProof.CompositionErrorBudget

@[expose] public section

open Finset

namespace Last.Signs

set_option maxHeartbeats 850000 in
/-- The score-comparison error of Corollary 59 under the uniform law.
The terms involving cutoff replacement and tilt shift vanish exactly. -/
theorem uniform_score_budget {r : ℕ} {A : ℝ} (A1 : 1 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n m : ℕ} {c : Fin n → ℝ} {S h z U E cp : ℝ},
      0 < m → 0 ≤ S → 0 ≤ h → 0 ≤ z → z ≤ 1 → h * S ^ 2 ≤ 1 →
      normSq c ≤ A * S ^ 2 →
      S / √(m : ℝ) ≤ z → (1 + h * S ^ 2) / √(m : ℝ) ≤ z →
      0 ≤ U → U ≤ A * S ^ 4 → 0 ≤ cp → cp ≤ 24 * r →
      scoreComparisonError r cp 1 (tiltVariance r (A * h) 1 (fun _ : Fin n => 0)) U
        (scoreEight m c) (designationGap m A (A * h) 1 (fun _ : Fin n => 0) c) E
        (tiltShiftError m (n - m) (A * h) (A * h) 1 (fun _ : Fin n => 0) c) ≤
      D * (z * (1 + h * S ^ 2)) := by
  let W := 1000 * A + (1 + 1024 * ((2 : ℝ) + ((16 : ℕ).factorial : ℝ)) * Real.exp 4) * A
  let K := A + W
  let R := 24 * (r : ℝ)
  let D := (r : ℝ) * (12 * R * K ^ 3 + 2 * K * (1 + R * K ^ 3)) + 1
  have A0 : 0 ≤ A := by linarith
  have W0 : 0 ≤ W := by dsimp [W]; positivity
  have K1 : 1 ≤ K := by dsimp [K]; linarith
  have K0 : 0 ≤ K := zero_le_one.trans K1
  have D0 : 0 < D := by dsimp [D, R]; positivity
  refine ⟨D, D0, ?_⟩
  intro n m c S h z U E cp hm S0 h0 z0 z1 scale norm ρ bp U0 Ubound cp0 cpR
  let P := √(m : ℝ)
  let B := 1 + h * S ^ 2
  have P0 : 0 < P := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have b0 : 0 ≤ B / P := div_nonneg B0 P0.le
  obtain ⟨_, rfl, G0, Gbound, J0, Jbound⟩ := zero_tilt_score_errors A1 S0 h0 hm z0 norm scale ρ
  have Gbound' : designationGap m A (A * h) 1 (fun _ => 0) c ≤ (K * (B / P)) ^ 4 := by
    change _ ≤ _
    have Ka : W ≤ K := by dsimp [K]; linarith
    have eq : W * B / P = W * (B / P) := by ring
    exact (Gbound.trans_eq (congrArg (· ^ (4 : ℕ)) eq)).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right Ka b0) 4)
  have Jbound' : scoreEight m c ≤ (K * z) ^ 8 :=
    Jbound.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (show W ≤ K by dsimp [K]; linarith) z0) 8)
  have Ubound' : U ≤ (K * S) ^ 4 := by
    have KA : A ≤ K := by dsimp [K]; linarith
    have kp : A ≤ K ^ 4 := KA.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ K1 (by norm_num : (1 : ℕ) ≤ 4))
    rw [mul_pow]
    exact Ubound.trans (mul_le_mul_of_nonneg_right kp (by positivity))
  have b := score_comparison_budget (r := (r : ℝ)) (A := K) (C := cp)
    (V := 0) (E := 0) (D := 0) (Nat.cast_nonneg r) K1 cp0 h0 S0 P0 z0 z1
    le_rfl zero_le_one (sq_nonneg _) U0 Ubound' J0 Jbound' G0 le_rfl (sq_nonneg _)
    ρ bp Gbound' (mul_nonneg z0 B0)
  have coef : (r : ℝ) * (12 * cp * K ^ 3 + 2 * K * (1 + cp * K ^ 3)) + 1 ≤ D := by
    dsimp [D, R]
    gcongr
  have vv : tiltVariance r (A * h) 1 (fun _ : Fin n => 0) = 0 := by simp [tiltVariance, normSq]
  have dd : tiltShiftError m (n - m) (A * h) (A * h) 1 (fun _ : Fin n => 0) c = 0 := by
    simp [tiltShiftError, normSq]
  rw [vv, dd]
  unfold scoreComparisonError
  simp only [zero_add, add_zero, Real.sqrt_zero, zero_mul, abs_one, mul_zero] at b ⊢
  exact b.trans (mul_le_mul_of_nonneg_right coef (mul_nonneg z0 B0))

end Last.Signs
