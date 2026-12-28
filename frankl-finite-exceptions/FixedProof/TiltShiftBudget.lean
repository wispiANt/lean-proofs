module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Last

/-- The discrepancy of the designation densities and their tilt
expansion cost only a small multiple of 1 + hS². -/
theorem tilt_shift_scalar_budget {r A h S P M N z β η u v : ℝ}
    (r0 : 0 ≤ r) (A0 : 0 ≤ A) (h0 : 0 ≤ h) (S0 : 0 ≤ S) (P0 : 0 < P)
    (mP : M = P ^ 2) (N0 : 0 < N) (Nhalf : M ≤ 2 * N)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (β0 : 0 ≤ β) (βz : β ≤ z) (η0 : 0 ≤ η) (ηz : η ≤ z)
    (iP : 1 / P ≤ z) (sP : S / P ≤ z)
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (ub : u ≤ A * S) (vb : v ≤ 2 * A * S) :
    let κ := 2 * r * h
    let δ := η * (r * h) + 1 / M + 1 / N
    (16 * β * κ + 4 * κ / M + 4 * κ / N + 2 * δ) * (u * v) ≤
      2 * A ^ 2 * (58 * r + 6) * (z * (1 + h * S ^ 2)) := by
  intro κ δ
  have M0 : 0 < M := by rw [mP]; positivity
  have im : 1 / M ≤ z := by
    rw [mP, show 1 / P ^ 2 = (1 / P) ^ 2 by rw [div_pow, one_pow]]
    have h := pow_le_pow_left₀ (one_div_nonneg.mpr P0.le) iP 2
    nlinarith only [h, mul_le_of_le_one_left z0 z1]
  have iN : 1 / N ≤ 2 / M := by
    rw [div_le_div_iff₀ N0 M0]
    linarith only [Nhalf]
  have iNz := iN.trans (show 2 / M ≤ 2 * z by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left im (by norm_num : (0 : ℝ) ≤ 2))
  have k0 : 0 ≤ κ := by dsimp [κ]; positivity
  have δ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have coeff : 16 * β * κ + 4 * κ / M + 4 * κ / N + 2 * δ ≤
      58 * (r * h) * z + 6 / M := by
    have z₁ := mul_le_mul_of_nonneg_right βz (show 0 ≤ 16 * κ by positivity)
    have z₂ := mul_le_mul_of_nonneg_left im (show 0 ≤ 4 * κ by positivity)
    have z₃ := mul_le_mul_of_nonneg_left iNz (show 0 ≤ 4 * κ by positivity)
    have z₄ := mul_le_mul_of_nonneg_right ηz (mul_nonneg r0 h0)
    dsimp only [κ, δ] at *
    simp only [div_eq_mul_inv, one_mul] at z₁ z₂ z₃ z₄ iN ⊢
    linarith only [z₁, z₂, z₃, z₄, iN]
  have uvm : u * v ≤ 2 * A ^ 2 * S ^ 2 := (mul_le_mul ub vb v0 (by positivity)).trans_eq (by ring)
  have sm : S ^ 2 / M ≤ z := by
    rw [mP, ← div_pow]
    have a := pow_le_pow_left₀ (div_nonneg S0 P0.le) sP 2
    nlinarith only [a, mul_le_of_le_one_left z0 z1]
  have hS : h * S ^ 2 ≤ 1 + h * S ^ 2 := by linarith
  have hS0 : 0 ≤ h * S ^ 2 := by positivity
  have C1 : z ≤ z * (1 + h * S ^ 2) := le_mul_of_one_le_right z0 (by linarith)
  calc
    _ ≤ (58 * (r * h) * z + 6 / M) * (2 * A ^ 2 * S ^ 2) :=
      mul_le_mul coeff uvm (mul_nonneg u0 v0) (by positivity)
    _ = (58 * r * z * (2 * A ^ 2)) * (h * S ^ 2) + 6 * (2 * A ^ 2) * (S ^ 2 / M) := by ring
    _ ≤ (58 * r * z * (2 * A ^ 2)) * (1 + h * S ^ 2) + 6 * (2 * A ^ 2) * (z * (1 + h * S ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hS (by positivity))
        (mul_le_mul_of_nonneg_left (sm.trans C1) (by positivity))
    _ = _ := by ring

end Last
