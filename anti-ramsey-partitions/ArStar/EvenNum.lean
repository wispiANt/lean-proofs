module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Tactic

@[expose] public section

/-! Numerical facts for the even step. -/

namespace ArStar

/-- What is known about the number `b` of missing top colours in the even step. -/
lemma b_le_cube {m c b : ℕ} (hm : 3 ≤ m) (hc : c ≤ m / 2)
    (hb : (b : ℤ) ≤ (c - 2) * m ^ 2 + 3 * m - 1 - c) : 2 * b ≤ m ^ 3 := by
  have h2 : (2 * c : ℤ) ≤ m := by omega
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have : (2 * b : ℤ) ≤ m ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (m : ℤ))]
  exact_mod_cast this

lemma choose5 {m k : ℕ} (hm : 12 ≤ m) (hk : 5 ≤ k) : m ^ 3 < (m - 1 + k).choose k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : (n + 5).choose 5 ≤ (n + 1 - 1 + k).choose k := by
    rw [Nat.add_sub_cancel, Nat.choose_symm_add.symm, ← Nat.choose_symm_add (a := n) (b := k)]
    exact Nat.choose_le_choose _ (by omega)
  refine lt_of_lt_of_le ?_ h1
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (n + 5) 5
  simp only [Nat.descFactorial, Nat.factorial] at h2
  have : (n + 5 - 4) * ((n + 5 - 3) * ((n + 5 - 2) * ((n + 5 - 1) * ((n + 5 - 0) * 1))))
      = (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) := by
    simp only [show n + 5 - 4 = n + 1 by omega, show n + 5 - 3 = n + 2 by omega,
      show n + 5 - 2 = n + 3 by omega, show n + 5 - 1 = n + 4 by omega, Nat.sub_zero]; ring
  rw [this] at h2
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 11 := ⟨n - 11, by omega⟩
  nlinarith [h2, Nat.zero_le t, pow_pos (show 0 < t + 1 by omega) 5, Nat.zero_le (t^2),
    Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]

lemma choose4 {m k : ℕ} (hm : 12 ≤ m) (hk : 4 ≤ k) : m ^ 3 < 2 * (m + k).choose k := by
  have h1 : (m + 4).choose 4 ≤ (m + k).choose k := by
    rw [← Nat.choose_symm_add (a := m) (b := 4), ← Nat.choose_symm_add (a := m) (b := k)]
    exact Nat.choose_le_choose _ (by omega)
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 2 h1)
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (m + 4) 4
  simp only [Nat.descFactorial, Nat.factorial] at h2
  have : (m + 4 - 3) * ((m + 4 - 2) * ((m + 4 - 1) * ((m + 4 - 0) * 1)))
      = (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
    simp only [show m + 4 - 3 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 1 = m + 3 by omega, Nat.sub_zero]; ring
  rw [this] at h2
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 12 := ⟨m - 12, by omega⟩
  nlinarith [h2, Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4)]

/-- Singletons: first, weaker, bound on `b`. -/
lemma num_one {m c b : ℕ} (hm : 3 ≤ m) (hc : c ≤ m / 2) (hc6 : 6 ≤ m → c ≤ m / 2 - 1)
    (hb : (b : ℤ) ≤ (c - 2) * m ^ 2 + 3 * m - 1 - c) :
    2 * b < (2 * m - 1 - 1).choose (m - 1) := by
  rcases Nat.lt_or_ge m 12 with h | h
  · interval_cases m <;> norm_num [Nat.choose] at * <;> omega
  · have := b_le_cube hm hc hb
    have h2 := choose5 h (show 5 ≤ m - 1 by omega)
    rw [show m - 1 + (m - 1) = 2 * m - 1 - 1 by omega] at h2
    omega

lemma num_half {m c b a : ℕ} (hm : 3 ≤ m) (hc : c ≤ m / 2) (hc6 : 6 ≤ m → c ≤ m / 2 - 1)
    (hb : (b : ℤ) ≤ (c - 2) * m ^ 2 + m - c) (ha : 1 ≤ a) (h2a : 2 * a ≤ m) :
    2 * b < (2 * m - a - 1).choose (m - a) := by
  rcases Nat.lt_or_ge m 12 with h | h
  · interval_cases m <;> (have ha' : a ≤ 5 := by omega) <;> interval_cases a <;>
      norm_num [Nat.choose] at * <;> omega
  · have := b_le_cube (b := b) hm hc (by linarith)
    have h2 := choose5 h (show 5 ≤ m - a by omega)
    rw [show m - 1 + (m - a) = 2 * m - a - 1 by omega] at h2
    omega

lemma num_third {m c b a : ℕ} (hm : 3 ≤ m) (hc : c ≤ m / 2) (hc6 : 6 ≤ m → c ≤ m / 2 - 1)
    (hb : (b : ℤ) ≤ (c - 2) * m ^ 2 + m - c) (ha : m < 2 * a) (h3a : 3 * a ≤ 2 * m) :
    b < (2 * m - a).choose (m - a) := by
  rcases Nat.lt_or_ge m 12 with h | h
  · interval_cases m <;> (have ha' : a ≤ 7 := by omega) <;> (have ha2 : 2 ≤ a := by omega) <;>
      interval_cases a <;> norm_num [Nat.choose] at * <;> omega
  · have := b_le_cube (b := b) hm hc (by linarith)
    have h2 := choose4 h (show 4 ≤ m - a by omega)
    rw [show m + (m - a) = 2 * m - a by omega] at h2
    omega

end ArStar
