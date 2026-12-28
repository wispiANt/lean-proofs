module

public import Joined.Last.Avg
public import FixedProof.Scores.Tail
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
open scoped Classical

namespace Last

private theorem fourth_sub_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (|a| ^ 4 + |b| ^ 4) := by
  have h₁ : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a + b)]
  have h₂ := pow_le_pow_left₀ (sq_nonneg (a - b)) h₁ 2
  have h₃ : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
    nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]
  rw [show |a| ^ 4 = a ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul],
    show |b| ^ 4 = b ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
  nlinarith only [h₂, h₃]

/-- An exceptional set of sufficiently small uniform probability costs
at most one unit on the weighted residual scale. -/
theorem bad_residual_le_scale {n m : ℕ} (T Z W : Equiv.Perm (Fin n) → ℝ)
    (good : Equiv.Perm (Fin n) → Prop) (w0 : ∀ σ, 0 ≤ W σ) (w1 : ∀ σ, W σ ≤ 1)
    {P M A : ℝ} (P0 : 0 < P)
    (momT : avg n m (fun σ => |T σ| ^ 4) ≤ M * P ^ 8)
    (momZ : avg n m (fun σ => |Z σ| ^ 4) ≤ M * P ^ 8)
    (bad : avg n m (fun σ => ii (¬ good σ)) ≤ A / P ^ 8)
    (large : 16 * M * A ≤ P ^ 2) :
    avg n m (fun σ => if good σ then 0 else W σ * (T σ - Z σ) ^ 2) ≤ P := by
  let S := fun σ => (T σ - Z σ) ^ 2
  let p := fun σ => ii (¬ good σ)
  have hs : avg n m (fun σ => S σ ^ 2) ≤ 16 * M * P ^ 8 := by
    calc
      _ ≤ avg n m (fun σ => 8 * (|T σ| ^ 4 + |Z σ| ^ 4)) := by
        exact avg_mono fun σ _ => (show S σ ^ 2 = (T σ - Z σ) ^ 4 by dsimp [S]; ring).le.trans
          (fourth_sub_le _ _)
      _ ≤ _ := by rw [avg_mul, avg_add]; linarith only [momT, momZ]
  have s0 : 0 ≤ avg n m (fun σ => S σ ^ 2) := avg_nonneg fun _ _ => sq_nonneg _
  have p0 : 0 ≤ avg n m p := avg_nonneg fun _ _ => ii_nonneg _
  have pSq : (avg n m fun σ => p σ ^ 2) = avg n m p := avg_congr fun _ _ => ii_sq _
  have cs := avg_mul_sq_le (n := n) (m := m) S p
  rw [pSq] at cs
  have prod := mul_le_mul hs bad p0 (s0.trans hs)
  have exp : (16 * M * P ^ 8) * (A / P ^ 8) = 16 * M * A := by field_simp [P0.ne']
  rw [exp] at prod
  refine (avg_mono fun σ _ => ?_).trans (le_of_sq_le_sq ((cs.trans prod).trans large) P0.le)
  by_cases g : good σ
  · rw [if_pos g, show p σ = 0 from ii_false (not_not_intro g), mul_zero]
  · rw [if_neg g, show p σ = 1 from ii_true g, mul_one]
    exact mul_le_of_le_one_left (sq_nonneg _) (w1 σ)

end Last
