module

public import Gram.Bounds

@[expose] public section

noncomputable section
namespace Gram
variable {m n : ℕ}

/-- One more independent draw avoids the previous m labels with probability 1-m/n. -/
lemma q_succ (hn : m < n) :
    q (m+1) n = q m n * (1 - (m : ℝ)/n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold q
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn.le, pow_succ]
  field_simp

def pairs (m n : ℕ) : ℝ := (m : ℝ) * (m - 1 : ℝ) / (2*n)

lemma pair_step (hn : m < n) :
    pairs (m+1) n = pairs m n + (m : ℝ)/n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold pairs
  push_cast
  field_simp
  ring

lemma pair_pos (m n : ℕ) : 0 ≤ pairs m n := by
  cases m with
  | zero => simp [pairs]
  | succ m =>
    simp only [pairs, Nat.cast_succ, add_sub_cancel_right]
    positivity

theorem collisions (hn : m ≤ n) :
    pairs m n / (1 + pairs m n) ≤ 1 - q m n ∧ 1 - q m n ≤ pairs m n := by
  have e (k : ℕ) : 0 ≤ q k n := by unfold q; positivity
  have u (k : ℕ) (hk : k ≤ n) : q k n ≤ 1 := by
    by_cases h : n = 0
    · subst n; have : k = 0 := by omega
      simp [q,this]
    exact (div_le_one (by have : 0 < n := Nat.pos_of_ne_zero h; positivity)).mpr
      (by exact_mod_cast Nat.descFactorial_le_pow n k)
  induction m with
  | zero => simp [pairs, q]
  | succ m ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    have hp := pair_pos m n
    have hx : 0 ≤ (m : ℝ)/n := by positivity
    rw [div_le_iff₀ (by positivity)] at lo
    rw [q_succ hn, pair_step hn, div_le_iff₀ (by positivity)]
    constructor
    · have h := mul_nonneg (mul_nonneg (e m) hx) (add_nonneg hp hx)
      linarith
    · nlinarith [mul_le_of_le_one_left hx (u m (by omega))]

/-- The macroscopic range of (A). -/
theorem A_large (hm : 2 ≤ m) (hn : m ≤ n) (h : n ≤ 6*m) :
    0 ≤ delta m n ∧ delta m n ≤ 6 * ((Real.sqrt n)⁻¹ + (m : ℝ)/n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e : (1 : ℝ) ≤ 6 * ((m : ℝ)/n) := by
    rw [← mul_div_assoc, le_div_iff₀ hp, one_mul]
    exact_mod_cast h
  obtain ⟨a,b⟩ := (baseline hm hn).1
  exact ⟨a, by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ))]⟩

end Gram
