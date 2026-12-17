module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Threewise

variable {n : ℕ} (A : Finset (Finset (Fin n)))

def Intersects : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, (x ∩ y ∩ z).Nonempty

def Increasing : Prop := ∀ x ∈ A, ∀ y, x ⊆ y → y ∈ A

def Regular : Prop :=
  ∀ i j : Fin n, (A.filter fun x => i ∈ x).card = (A.filter fun x => j ∈ x).card

def Symmetric : Prop :=
  ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ i = j ∧
    ∀ x : Finset (Fin n), x ∈ A ↔ x.map σ.toEmbedding ∈ A

def Bound (c : ℝ) : Prop :=
  (A.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - c * (n : ℝ) ^ (1 / 21 : ℝ))

/-- Frankston, Kahn and Narayanan, section 4. -/
theorem regular_increasing :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset (Finset (Fin n)),
      Intersects A → Regular A → Increasing A → Bound A c := by
  sorry

/-- Ellis and Narayanan, Conjecture 3.1, with a common constant for both classes. -/
theorem symmetric :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset (Finset (Fin n)),
      Intersects A → (Symmetric A ∨ (Regular A ∧ Increasing A)) → Bound A c := by
  sorry

end Threewise
