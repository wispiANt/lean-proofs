module

public import Mathlib

@[expose] public section

/-!
# Unit-move gains as rational inequalities

`p` is the share `2^(-min b)/S` of one minimum; `n = L - 1`; `D` the spread.
These are the numerical cores of the two moves; the tuple-level identities
`H' / H = gain` are not formalised here.
-/

namespace ErdosRothschild.Optimisation

/-- Lowering the length: if `(L-1) p ≥ 1` then `B = p (2-p)^(L-1) > 1`. -/
theorem gain_length {n : ℕ} {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 ≤ (n : ℚ) * p) :
    1 < p * (2 - p) ^ n := by
  have hn2 : 1 < n := by
    by_contra hc
    have : (n : ℚ) ≤ 1 := by exact_mod_cast (not_lt.mp hc)
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hq : 0 < 1 - p := by linarith
  have hm : (0 : ℚ) ≤ m := by positivity
  have hb := one_add_mul_le_pow (a := 1 - p) (by linarith) m
  rw [show (1 : ℚ) + (1 - p) = 2 - p by ring] at hb
  rw [show (2 - p) ^ (m + 2) = (2 - p) ^ m * (2 - p) ^ 2 by ring]
  have h1 : (1 + m * (1 - p)) * (2 - p) ^ 2 ≤ (2 - p) ^ m * (2 - p) ^ 2 :=
    mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have q2 : 0 < (1 - p) ^ 2 := by positivity
  have q3 : 0 ≤ (m : ℚ) * (1 - p) ^ 2 := by positivity
  have q4 : 0 ≤ (m : ℚ) * (1 - p) ^ 3 := by positivity
  have h2 : 1 + ((m : ℚ) + 2) * (1 - p) < (1 + m * (1 - p)) * (2 - p) ^ 2 := by nlinarith
  have h4 := mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 h1) hp0
  push_cast at hn
  have h5 : (1 : ℚ) - p ≤ ((m : ℚ) + 2) * p * (1 - p) := by
    nlinarith [mul_le_mul_of_nonneg_right hn hq.le]
  nlinarith

/-- Smoothing at spread `D ≥ 2` when `(L-1) p < 1`:
`A = 2^(D-1) (1 - (1/2 - 2^(-D)) p)^L > 1`. -/
theorem gain_smooth {L D : ℕ} {p : ℚ} (hL : 2 ≤ L) (hD : 2 ≤ D) (hp0 : 0 < p) (hp1 : p < 1)
    (h : ((L : ℚ) - 1) * p < 1) :
    1 < 2 ^ (D - 1) * (1 - (1 / 2 - (1 / 2) ^ D) * p) ^ L := by
  have hL' : (2 : ℚ) ≤ L := by exact_mod_cast hL
  rcases Nat.eq_or_lt_of_le hD with e | hD3
  · subst e
    have hb := one_add_mul_le_pow (a := -(p / 4)) (by linarith) L
    rw [show (2 : ℚ) ^ (2 - 1) = 2 by norm_num,
      show (1 : ℚ) - (1 / 2 - (1 / 2) ^ 2) * p = 1 + -(p / 4) by ring]
    nlinarith
  · have h4 : (4 : ℚ) ≤ 2 ^ (D - 1) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 2 ≤ D - 1)
      norm_num at this ⊢
      linarith
    have hhalf : (0 : ℚ) ≤ (1 / 2) ^ D := by positivity
    have hbase : 1 - p / 2 ≤ 1 - (1 / 2 - (1 / 2) ^ D) * p := by nlinarith
    have hmono : (1 - p / 2) ^ L ≤ (1 - (1 / 2 - (1 / 2) ^ D) * p) ^ L :=
      pow_le_pow_left₀ (by linarith) hbase L
    have hq : (1 : ℚ) / 4 < (1 - p / 2) ^ L := by
      rcases Nat.eq_or_lt_of_le hL with e | hL3
      · subst e; nlinarith
      · have hL3' : (3 : ℚ) ≤ L := by exact_mod_cast hL3
        have hb := one_add_mul_le_pow (a := -(p / 2)) (by linarith) L
        rw [show (1 : ℚ) + -(p / 2) = 1 - p / 2 by ring] at hb
        have hp2 : 2 * p < 1 := by nlinarith
        nlinarith
    have hpos : (0 : ℚ) ≤ (1 - (1 / 2 - (1 / 2) ^ D) * p) ^ L := by
      apply pow_nonneg; linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hpos]

end ErdosRothschild.Optimisation
