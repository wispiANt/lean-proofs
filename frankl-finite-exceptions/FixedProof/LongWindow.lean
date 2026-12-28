module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Last

/-- The long clip of Lemma 62 satisfies the room requirements of
Proposition 60, Lemma 44 and the log-free Lemma 45. -/
theorem long_window_geometry {r m : ℕ} (hr : 3 ≤ r) (hm : 0 < m)
    (room : 12 * (r : ℝ) ^ 3 ≤ (m : ℝ) ^ (2 / 5 : ℝ))
    (compositionRoom : 64 * (r : ℝ) * ((r : ℝ) - 1) ≤ (m : ℝ) ^ (2 / 5 : ℝ))
    (thirdMomentRoom : ((r : ℝ) - 1) ^ 3 ≤ (m : ℝ) ^ (1 / 5 : ℝ)) :
    let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    let B := (r - 1) * L
    1 ≤ L ∧ 12 * r ^ 3 * L ≤ m ∧
      (B : ℝ) ≤ (m : ℝ) / (64 * r) ∧ (B : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 := by
  let M : ℝ := m
  let L := ⌊M ^ (3 / 5 : ℝ)⌋₊
  let B := (r - 1) * L
  have hM : 0 < M := by unfold M; exact_mod_cast hm
  have M1 : 1 ≤ M := by unfold M; exact_mod_cast (show 1 ≤ m by omega)
  have hL : (L : ℝ) ≤ M ^ (3 / 5 : ℝ) := Nat.floor_le (by positivity)
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have b0 : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have Bcast : (B : ℝ) = ((r : ℝ) - 1) * L := by
    unfold B
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
  have P : M ^ (2 / 5 : ℝ) * M ^ (3 / 5 : ℝ) = M := by
    rw [← Real.rpow_add hM]
    norm_num
  have L3 : (M ^ (3 / 5 : ℝ)) ^ 3 = M ^ (9 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hM.le]
    norm_num
  refine ⟨(Nat.one_le_floor_iff (M ^ (3 / 5 : ℝ))).mpr
    (Real.one_le_rpow M1 (by norm_num)), ?_, ?_, ?_⟩
  · have bound : 12 * (r : ℝ) ^ 3 * (L : ℝ) ≤ M := by
      calc
        _ ≤ M ^ (2 / 5 : ℝ) * M ^ (3 / 5 : ℝ) :=
          mul_le_mul room hL (Nat.cast_nonneg L) (by positivity)
        _ = _ := P
    unfold M at bound
    exact_mod_cast bound
  · rw [Bcast, le_div_iff₀ (by positivity)]
    change (((r : ℝ) - 1) * (L : ℝ)) * (64 * r) ≤ M
    rw [show (((r : ℝ) - 1) * (L : ℝ)) * (64 * r) = (64 * r * (r - 1)) * L by ring]
    exact (mul_le_mul compositionRoom hL (Nat.cast_nonneg L) (by positivity)).trans_eq P
  · rw [Bcast, mul_pow]
    change ((r : ℝ) - 1) ^ 3 * (L : ℝ) ^ 3 ≤ M ^ 2
    have hl : (L : ℝ) ^ 3 ≤ M ^ (9 / 5 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg L) hL _).trans_eq L3
    refine (mul_le_mul thirdMomentRoom hl (pow_nonneg (Nat.cast_nonneg L) _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hM]
    norm_num

end Last
