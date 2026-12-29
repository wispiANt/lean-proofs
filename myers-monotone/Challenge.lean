module

public import Mathlib

@[expose] public section

/-! Definitions and the final statement for all positive `k` and `n`. -/
open Finset
namespace Myers
set_option linter.all false
instance instDecidableStrictMonoOnFinCoePermCoeFinset_myers {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Decidable (StrictMonoOn π s) :=
  inferInstanceAs (Decidable (∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a < b → π a < π b))
instance instDecidableStrictAntiOnFinCoePermCoeFinset_myers {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Decidable (StrictAntiOn π s) :=
  inferInstanceAs (Decidable (∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a < b → π b < π a))


/-- The number of monotone (increasing or decreasing) subsequences of length `j`. A subsequence is
identified with its set of positions. -/
def monoCount {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) : ℕ :=
  #((powersetCard j (univ : Finset (Fin n))).filter fun s : Finset (Fin n) =>
    StrictMonoOn π (s : Set (Fin n)) ∨ StrictAntiOn π (s : Set (Fin n)))

/-- Myers' number `M_k(n)`, written as in his paper. -/
def myersNumber (k n : ℕ) : ℕ :=
  (n % k) * (⌈(n : ℚ) / k⌉₊).choose (k + 1) + (k - n % k) * (⌊(n : ℚ) / k⌋₊).choose (k + 1)

/-- The form used in the proof. -/
def F (k n : ℕ) : ℕ := (k - n % k) * (n / k).choose (k + 1) + (n % k) * (n / k + 1).choose (k + 1)

/-- Conjecture 2 of Myers, with the attainment that he proves. -/
def Statement : Prop := ∀ k n : ℕ, 0 < k → 0 < n →
  (∀ π : Equiv.Perm (Fin n), myersNumber k n ≤ monoCount π (k + 1)) ∧
  ∃ π : Equiv.Perm (Fin n), monoCount π (k + 1) = myersNumber k n

theorem myers : Statement := by
  sorry

end Myers
