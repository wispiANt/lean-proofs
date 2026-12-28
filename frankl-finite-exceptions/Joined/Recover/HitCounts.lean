module

public import Mathlib.Tactic
public import Joined.Recover.Statements

@[expose] public section

namespace Window.Recover

/-- The ratio of the central atom counts at adjacent pure widths. -/
theorem avoidance_ratio : Stmt_10_1_ratio := by
  intro a j hr hj hm hW hW'
  have hmstep : width a (j + 1) = width a j + a.r := by
    simp [width, Nat.mul_add, Nat.add_assoc]
  have hwidth : width a (j + 1) - a.r = width a j := by omega
  have hrest : a.n - width a j - a.r = a.n - width a (j + 1) := by omega
  have hL : a.d - j ≠ 0 := by omega
  have hLstep : a.d - j - 1 = a.d - (j + 1) := by omega
  unfold pureAtom at hW hW' ⊢
  rw [oneHit, oneHit, ite_eq_right hL, ite_eq_right (by omega), hwidth, hrest, hLstep,
    Nat.add_sub_cancel j 1]
  have hA : ((width a j).choose j : ℝ) ≠ 0 := by
    intro h
    simp [h] at hW
  have hB : ((a.n - width a j).choose (a.d - j) : ℝ) ≠ 0 := by
    intro h
    simp [h] at hW
  have hC : ((width a (j + 1)).choose (j + 1) : ℝ) ≠ 0 := by
    intro h
    simp [h] at hW'
  have hr' : (a.r : ℝ) ≠ 0 := by positivity
  field_simp

/-- The probability of exactly one hit is bounded by the expected hit count. -/
theorem avoidance_markov : Stmt_10_1_markov := by
  intro N L r hr hL
  rcases L with _ | L
  · simp [oneHit, hitMean]
  by_cases h0 : r = 0
  · simp [oneHit, hitMean, h0]
  have hchoose : ((N.choose (L + 1) : ℕ) : ℝ) > 0 := by
    exact_mod_cast Nat.choose_pos hL
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hcount : ((n + 1 - r).choose L : ℝ) ≤ n.choose L := by
    exact_mod_cast Nat.choose_le_choose L (by omega : n + 1 - r ≤ n)
  have hchooseRatio : (n.choose L : ℝ) / (n + 1).choose (L + 1) =
      ((L : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [div_eq_div_iff (ne_of_gt hchoose) (by positivity)]
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n L :
      n.choose L * (n + 1) = (L + 1) * (n + 1).choose (L + 1))
  simp only [oneHit, hitMean, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  calc
    _ ≤ (r : ℝ) * (n.choose L : ℝ) / (n + 1).choose (L + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by positivity))
        hchoose.le
    _ = _ := by rw [mul_div_assoc, hchooseRatio, ← mul_div_assoc]; push_cast; rfl


/-- Falling factorial form of the one-hit count. -/
theorem oneHit_falling (N L r : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hrN : r ≤ N) (hfit : L - 1 ≤ N - r) :
    oneHit N L r =
      (r : ℝ) * L * ((N - L).descFactorial (r - 1) : ℝ) /
        (N.descFactorial r : ℝ) := by
  have hLN : L ≤ N := by omega
  have hnr : r - 1 ≤ N - L := by omega
  have hrest : N - r - (L - 1) = N - L - (r - 1) := by omega
  have hfactorial : ((L.factorial : ℕ) : ℝ) =
      (L : ℝ) * ((L - 1).factorial : ℝ) := by
    exact_mod_cast (by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
      simp [Nat.factorial_succ] : L.factorial = L * (L - 1).factorial)
  have h₁ : ((N.choose L : ℕ) : ℝ) * L.factorial * (N - L).factorial =
      N.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hLN
  have h₂ : (((N - r).choose (L - 1) : ℕ) : ℝ) *
      (L - 1).factorial * (N - L - (r - 1)).factorial = (N - r).factorial := by
    rw [← hrest]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hfit
  have h₃ : ((N - r).factorial : ℝ) * N.descFactorial r = N.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hrN
  have h₄ : ((N - L - (r - 1)).factorial : ℝ) * (N - L).descFactorial (r - 1) =
      (N - L).factorial := by exact_mod_cast Nat.factorial_mul_descFactorial hnr
  rw [oneHit, ite_eq_right hL.ne']
  have hc : (N.choose L : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hLN).ne'
  have hd : (N.descFactorial r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hrN).ne'
  field_simp
  apply mul_right_cancel₀ (show ((L - 1).factorial : ℝ) *
      (N - L - (r - 1)).factorial ≠ 0 by positivity)
  calc
    _ = (((N - r).choose (L - 1) : ℕ) : ℝ) *
        (L - 1).factorial * (N - L - (r - 1)).factorial * N.descFactorial r := by ring
    _ = ((N - r).factorial : ℝ) * N.descFactorial r := by rw [h₂]
    _ = (N.factorial : ℝ) := h₃
    _ = _ := by
      rw [← h₁, hfactorial, ← h₄]
      ring

end Window.Recover
