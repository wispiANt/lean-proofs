module

public import FixedProof.CutLongWindow

@[expose] public section

namespace Last

/-- The three rank scales written as integer powers of the same base. -/
theorem long_clip_powers {m : ℕ} (hm : 0 < m) :
    let U := (m : ℝ) ^ (1 / 10 : ℝ)
    let P := √(m : ℝ)
    let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    1 ≤ U ∧ P = U ^ 5 ∧ (m : ℝ) = U ^ 10 ∧ (L : ℝ) ≤ U ^ 6 ∧
      (2 ≤ P → U ^ 6 / 2 ≤ (L : ℝ)) := by
  intro U P L
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have m0 : (0 : ℝ) ≤ m := by positivity
  have u1 : 1 ≤ U := Real.one_le_rpow m1 (by norm_num)
  have hP : P = U ^ 5 := by
    dsimp [P, U]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast m0]
    congr 1
    norm_num
  have hm' : (m : ℝ) = U ^ 10 := by
    dsimp [U]
    rw [← Real.rpow_mul_natCast m0]
    norm_num
  have R : U ^ 6 = (m : ℝ) ^ (3 / 5 : ℝ) := by
    dsimp [U]
    rw [← Real.rpow_mul_natCast m0]
    congr 1
    norm_num
  refine ⟨u1, hP, hm', ?_, ?_⟩
  · rw [R]
    exact Nat.floor_le (by positivity)
  · intro hP2
    have hi : U ^ 6 < (L : ℝ) + 1 := by rw [R]; exact Nat.lt_floor_add_one _
    have lo : P ≤ U ^ 6 := by rw [hP, pow_succ]; exact le_mul_of_one_le_right (by positivity) u1
    linarith only [lo, hi, hP2]

/-- Exponential decay at scale m^(1/10) dominates any power of √m. -/
theorem long_clip_exp_tail {P A z C : ℝ} (hA : 1 ≤ A) (hP : P = A ^ 5) (hz : 0 < z)
    (q : ℕ) :
    Real.exp (C - z * A) ≤ (Real.exp C * ((5 * q : ℕ).factorial : ℝ) / z ^ (5 * q)) / P ^ q := by
  have A0 : 0 < A := by linarith
  have P0 : 0 < P := by rw [hP]; positivity
  have expB := Real.pow_div_factorial_le_exp (z * A) (show 0 ≤ z * A by positivity) (5 * q)
  rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < P ^ q)]
  have eq : (z * A) ^ (5 * q) = z ^ (5 * q) * P ^ q := by rw [hP, mul_pow, pow_mul A]
  rw [eq] at expB
  have h := (div_le_iff₀ (show 0 < ((5 * q : ℕ).factorial : ℝ) by positivity)).mp expB
  have hp : 0 < z ^ (5 * q) := by positivity
  have b : P ^ q ≤ ((5 * q : ℕ).factorial : ℝ) / z ^ (5 * q) * Real.exp (z * A) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  have H := mul_le_mul_of_nonneg_left b (Real.exp_pos C).le
  calc
    _ ≤ _ := (H.trans_eq (by ring))

end Last
