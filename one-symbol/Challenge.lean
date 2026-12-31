module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace OneSymbol
variable {n k : ℕ}

def Agrees (F : Finset (Fin n → Fin k)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∃ i, x i = y i

def StableWords (G : Subgroup (Equiv.Perm (Fin n))) (F : Finset (Fin n → Fin k)) : Prop :=
  ∀ g ∈ G, ∀ x ∈ F, x ∘ g.symm ∈ F

def StableSets (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Finset (Fin n))) : Prop :=
  ∀ g ∈ G, ∀ S ∈ B, S.map g.toEmbedding ∈ B

def Increasing (B : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ B, ∀ T : Finset (Fin n), S ⊆ T → T ∈ B

def Meets (B : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ B, ∀ T ∈ B, (S ∩ T).Nonempty

noncomputable def mass (p : ℝ) (B : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ B, p ^ S.card * (1 - p) ^ (n - S.card)

noncomputable def loss (F : Finset (Fin n → Fin k)) : ℝ :=
  -Real.log ((F.card : ℝ) / (k : ℝ) ^ n)

/-- Growing-alphabet comparison. The action is represented by its image on sites. -/
theorem comparison (h D₀ : ℝ) (hh : 0 < h) (hD : 0 < D₀) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ k₀ : ℕ, 3 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ, 0 < n →
    |(k : ℝ)^2 * Real.log k / n - h| ≤ δ →
    ∀ G : Subgroup (Equiv.Perm (Fin n)), ∀ F : Finset (Fin n → Fin k),
    F.Nonempty → Agrees F → StableWords G F → loss F ≤ D₀ * ((n : ℝ) / k) →
    ∃ B : Finset (Finset (Fin n)), B.Nonempty ∧ Increasing B ∧ StableSets G B ∧ Meets B ∧
      -Real.log (mass (1 / (k : ℝ)) B) ≤
        loss F + C * ((n : ℝ) / k) * (Real.log (Real.log k) / Real.log k) := by
  sorry

end OneSymbol
