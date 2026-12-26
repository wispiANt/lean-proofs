module

public import CancellativeFive.Sharp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! The density statement: `ex₅(n) / binom(n,5) → 120/3125`, squeezed between
`P(n) ≥ ((n−4)/5)⁵` and `3125 ex₅(n) ≤ n⁵`. -/

namespace CancellativeFive

open Finset Filter Topology

theorem choose5 (n : ℕ) :
    120 * (n.choose 5 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  rcases Nat.lt_or_ge n 5 with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    obtain rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    all_goals norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := Nat.descFactorial_eq_factorial_mul_choose (m + 5) 5
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at this
    have e : ((m + 5).choose 5 : ℝ) * 120 = (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
      have : (m + 5).choose 5 * 120 = (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
        rw [show (120 : ℕ) = Nat.factorial 5 by rfl, mul_comm, ← this]
        simp only [show m + 5 - 0 = m + 5 by omega, show m + 5 - 1 = m + 4 by omega,
          show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
          show m + 5 - 4 = m + 1 by omega]
        ring
      exact_mod_cast this
    push_cast
    linarith

theorem P_lower (n : ℕ) : ((n : ℝ) - 4) ^ 5 ≤ 3125 * (P n : ℝ) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · have : ((n : ℝ) - 4) ^ 5 ≤ 0 := by
      have : (n : ℝ) - 4 ≤ 0 := by have : (n : ℝ) < 4 := by exact_mod_cast h
                                   linarith
      exact Odd.pow_nonpos (by decide) this
    have : (0 : ℝ) ≤ P n := Nat.cast_nonneg _
    linarith
  · unfold P
    push_cast
    rw [show (3125 : ℝ) = ∏ _j ∈ range 5, (5 : ℝ) by simp; norm_num, ← prod_mul_distrib,
      show ((n : ℝ) - 4) ^ 5 = ∏ _j ∈ range 5, ((n : ℝ) - 4) by simp]
    apply Finset.prod_le_prod₀
    · intro j _; have : (4 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    · intro j _
      have : n + j - 4 ≤ 5 * ((n + j) / 5) := by omega
      have h' : ((n + j - 4 : ℕ) : ℝ) ≤ ((5 * ((n + j) / 5) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub (show 4 ≤ n + j by omega)] at h'
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith

/-- **Density.** -/
theorem density_proof : Tendsto (fun n : ℕ => (ex₅ n : ℝ) / (n.choose 5 : ℝ))
    atTop (𝓝 (120 / 3125 : ℝ)) := by
  have hz : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have h1 : Tendsto (fun n : ℕ => (1 - (4 : ℝ) / n) ^ 5) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow 5
    simpa using this
  have lo : Tendsto (fun n : ℕ => 120 / 3125 * (1 - (4 : ℝ) / n) ^ 5) atTop (𝓝 (120 / 3125)) := by
    simpa using h1.const_mul (120 / 3125 : ℝ)
  have hi : Tendsto (fun n : ℕ => 120 / 3125 * ((1 - (4 : ℝ) / n) ^ 5)⁻¹) atTop
      (𝓝 (120 / 3125)) := by
    simpa using (h1.inv₀ (by norm_num)).const_mul (120 / 3125 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with n hn
    have n5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have n0 : (0 : ℝ) < n := by linarith
    have c := choose5 n
    have pl := P_lower n
    have pb : (P n : ℝ) ≤ ex₅ n := by exact_mod_cast balanced n
    have cpos : (0 : ℝ) < n.choose 5 := by exact_mod_cast Nat.choose_pos hn
    have cup : 120 * (n.choose 5 : ℝ) ≤ (n : ℝ) ^ 5 := by
      rw [c]
      have a1 : (n : ℝ) - 1 ≤ n := by linarith
      have a2 : (n : ℝ) - 2 ≤ n := by linarith
      have a3 : (n : ℝ) - 3 ≤ n := by linarith
      have a4 : (n : ℝ) - 4 ≤ n := by linarith
      have b4 : (0 : ℝ) ≤ n - 4 := by linarith
      calc (n : ℝ) * (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ n * n * n * n * n := by gcongr <;> linarith
        _ = (n : ℝ) ^ 5 := by ring
    rw [le_div_iff₀ cpos]
    have e : (1 - 4 / (n : ℝ)) = ((n : ℝ) - 4) / n := by field_simp
    rw [e, div_pow]
    have n5' : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    have : 120 / 3125 * (((n : ℝ) - 4) ^ 5 / (n : ℝ) ^ 5) * (n.choose 5 : ℝ)
        ≤ 120 / 3125 * (((n : ℝ) - 4) ^ 5 / (n : ℝ) ^ 5) * ((n : ℝ) ^ 5 / 120) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      have : (0 : ℝ) ≤ ((n : ℝ) - 4) ^ 5 := pow_nonneg (by linarith) 5
      positivity
    refine this.trans ?_
    rw [show 120 / 3125 * (((n : ℝ) - 4) ^ 5 / (n : ℝ) ^ 5) * ((n : ℝ) ^ 5 / 120)
      = ((n : ℝ) - 4) ^ 5 / 3125 by field_simp]
    linarith
  · filter_upwards [eventually_ge_atTop 5] with n hn
    have n5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have c := choose5 n
    have sb : 3125 * (ex₅ n : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast sharp_proof n
    have cpos : (0 : ℝ) < n.choose 5 := by exact_mod_cast Nat.choose_pos hn
    have clo : ((n : ℝ) - 4) ^ 5 ≤ 120 * (n.choose 5 : ℝ) := by
      rw [c]
      have b4 : (0 : ℝ) ≤ n - 4 := by linarith
      have q1 : (0 : ℝ) ≤ n * (n - 1) := by nlinarith
      have q2 : (0 : ℝ) ≤ n * (n - 1) * (n - 2) := mul_nonneg q1 (by linarith)
      have q3 : (0 : ℝ) ≤ n * (n - 1) * (n - 2) * (n - 3) := mul_nonneg q2 (by linarith)
      calc ((n : ℝ) - 4) ^ 5 = (n - 4) * (n - 4) * (n - 4) * (n - 4) * (n - 4) := by ring
        _ ≤ n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by gcongr <;> linarith
    have e : (1 - 4 / (n : ℝ)) = ((n : ℝ) - 4) / n := by field_simp
    rw [div_le_iff₀ cpos, e, div_pow, inv_div]
    have d4 : (0 : ℝ) < ((n : ℝ) - 4) ^ 5 := pow_pos (by linarith) 5
    rw [show 120 / 3125 * ((n : ℝ) ^ 5 / ((n : ℝ) - 4) ^ 5) * (n.choose 5 : ℝ)
      = (n : ℝ) ^ 5 / 3125 * ((120 * (n.choose 5 : ℝ)) / ((n : ℝ) - 4) ^ 5) by ring]
    have : 1 ≤ (120 * (n.choose 5 : ℝ)) / ((n : ℝ) - 4) ^ 5 := by rw [le_div_iff₀ d4]; linarith
    have n0 : (0 : ℝ) ≤ (n : ℝ) ^ 5 / 3125 := by positivity
    nlinarith

end CancellativeFive
