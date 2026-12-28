module

public import Joined.TrialPrivateRowMarginal

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

private theorem private_expect_power_bound {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ)
    (m : ℕ) (hm : m = 2 ∨ m = 4) :
    (𝔼 x ∈ S, f x) ^ m ≤ 𝔼 x ∈ S, f x ^ m := by
  have hsquare (g : Ω → ℝ) : (𝔼 x ∈ S, g x)^2 ≤ 𝔼 x ∈ S, g x ^ 2 := by
    by_cases hS : S.Nonempty
    · simpa only [mul_one, one_pow, expect_const hS] using
        expect_mul_sq_le_sq_mul_sq S g (fun _ => (1 : ℝ))
    · simp [not_nonempty_iff_eq_empty.mp hS]
  rcases hm with rfl | rfl
  · exact hsquare f
  · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (hsquare f) 2).trans
      (by simpa only [pow_mul] using hsquare (fun x => f x ^ (2 : ℕ)))

/-- Jensen along the actual sequence of private uniform steps. The
current row can be fixed, including when only the final marginal is
subsequently integrated. -/
theorem trial_private_path_power {α : Type*} [DecidableEq α] (M : Finset α)
    (steps : List Bool) (f : Finset α → ℝ) (X : Finset α)
    (m : ℕ) (hm : m = 2 ∨ m = 4) :
    trialPrivateRowTest M steps f X ^ m ≤
      trialPrivateRowTest M steps (fun Y => f Y ^ m) X := by
  induction steps generalizing X with
  | nil => exact le_rfl
  | cons step rest ih =>
    cases step with
    | false =>
      simp only [trialPrivateRowTest]
      exact (private_expect_power_bound X _ m hm).trans (expect_le_expect fun x _ => ih _)
    | true =>
      simp only [trialPrivateRowTest]
      exact (private_expect_power_bound (M \ X) _ m hm).trans (expect_le_expect fun x _ => ih _)

/-- The conditional private continuation tests used in the rank
comparison have squared L² norm and fourth-power L⁴ norm bounded by
the final cutoff event mass, along any feasible sequence of sizes. -/
theorem trial_private_path_mask_norm {α : Type*} [DecidableEq α] (M : Finset α)
    (steps : List Bool) (k l : ℕ) (f : Finset α → ℝ) (event : Finset α → Bool)
    (hsizes : ∃ sizes : ℕ → ℕ, sizes 0 = k ∧ sizes steps.length = l ∧
      ∀ j (hj : j < steps.length), sizes j ≤ M.card ∧ sizes (j+1) ≤ M.card ∧
        (if steps[j] then sizes (j+1) = sizes j + 1 else sizes j = sizes (j+1) + 1))
    (hf : ∀ Y ∈ powersetCard l M, |f Y| ≤ if event Y then (1 : ℝ) else 0)
    (m : ℕ) (hm : m = 2 ∨ m = 4) :
    (𝔼 X ∈ powersetCard k M, trialPrivateRowTest M steps f X ^ m) ≤
      𝔼 Y ∈ powersetCard l M, if event Y then (1 : ℝ) else 0 := by
  calc
    _ ≤ 𝔼 X ∈ powersetCard k M, trialPrivateRowTest M steps (fun Y => f Y ^ m) X :=
      expect_le_expect fun X _ => trial_private_path_power M steps f X m hm
    _ = 𝔼 Y ∈ powersetCard l M, f Y ^ m :=
      trial_private_row_path_marginal M steps k l _ hsizes
    _ ≤ _ := by
      apply expect_le_expect
      intro Y hY
      have heq : |f Y| ^ m = f Y ^ m := by
        rcases hm with rfl | rfl
        · exact sq_abs _
        · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
      rw [← heq]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hf Y hY) m
      rcases hm with rfl | rfl <;> cases hEvent : event Y <;> simpa [hEvent] using h

end Window.Pairs
