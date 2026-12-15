module
public import Fusible.FusBase

@[expose] public section

namespace FusibleNumber

/-- Run point s_j(y) = y + (2 - 2^(1-j)) m(y) is fusible with hmax = hmax y + j (j = 0 included). -/
theorem run_pt {y : ℚ} (hy : IsFusible y) (j : ℕ) :
    IsFusible (y + (2 - 2 / 2 ^ j) / 2 ^ (hmax y + 1)) ∧
    hmax (y + (2 - 2 / 2 ^ j) / 2 ^ (hmax y + 1)) = hmax y + j := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have e : y + (2 - 2 / 2 ^ 0) / 2 ^ (hmax y + 1) = y := by norm_num
    rw [e]
    exact ⟨hy, rfl⟩
  · have e : y + (2 - 2 / 2 ^ j) / 2 ^ (hmax y + 1) =
        y + (2 - 2 / 2 ^ j) * (1 / 2 ^ (hmax y + 1)) := by ring
    rw [e]
    exact cor13_aux hy j hj

theorem run_step (y : ℚ) (H j : ℕ) :
    y + (2 - 2 / 2 ^ (j + 1)) / 2 ^ (H + 1) =
      (y + (2 - 2 / 2 ^ j) / 2 ^ (H + 1)) + 1 / 2 ^ (H + j + 1) := by
  have e1 : (2 : ℚ) ^ (H + j + 1) = 2 ^ H * 2 ^ j * 2 := by ring
  have e2 : (2 : ℚ) ^ (H + 1) = 2 ^ H * 2 := by ring
  have e3 : (2 : ℚ) ^ (j + 1) = 2 ^ j * 2 := by ring
  rw [e1, e2, e3]
  field_simp
  ring

theorem run_close (y : ℚ) (H n : ℕ) :
    y + (2 - 2 / 2 ^ (n + 1)) / 2 ^ (H + 1) = y + 1 / 2 ^ H - 1 / 2 ^ (H + n + 1) := by
  have e1 : (2 : ℚ) ^ (H + n + 1) = 2 ^ H * 2 ^ n * 2 := by ring
  have e2 : (2 : ℚ) ^ (H + 1) = 2 ^ H * 2 := by ring
  have e3 : (2 : ℚ) ^ (n + 1) = 2 ^ n * 2 := by ring
  rw [e1, e2, e3]
  field_simp
  ring

/-- ENX Corollary 2.13: the fusibles in [y, y + 2 m(y)) are exactly the run points. -/
theorem run_char {y w : ℚ} (hy : IsFusible y) (hw : IsFusible w) (h1 : y ≤ w)
    (h2 : w < y + 1 / 2 ^ hmax y) :
    ∃ j : ℕ, w = y + (2 - 2 / 2 ^ j) / 2 ^ (hmax y + 1) ∧ hmax w = hmax y + j := by
  by_contra hne
  push Not at hne
  have key : ∀ j : ℕ, y + (2 - 2 / 2 ^ j) / 2 ^ (hmax y + 1) ≤ w := by
    intro j
    induction j with
    | zero =>
      have e : y + (2 - 2 / 2 ^ 0) / 2 ^ (hmax y + 1) = y := by norm_num
      rw [e]; exact h1
    | succ k ih =>
      have hk := run_pt hy k
      rcases eq_or_lt_of_le ih with heq | hlt
      · exact absurd (by rw [← heq]; exact hk.2) (hne k heq.symm)
      · by_contra hc
        apply gap hk.1 w hw
        refine ⟨hlt, ?_⟩
        rw [hk.2]
        have := run_step y (hmax y) k
        linarith
  have hd : 0 < y + 1 / 2 ^ hmax y - w := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℚ) < 1)
  have hk := key (n + 1)
  rw [run_close] at hk
  have hle : (1 : ℚ) / 2 ^ (hmax y + n + 1) ≤ (1 / 2) ^ n := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

end FusibleNumber
