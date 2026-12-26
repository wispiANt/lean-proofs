module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
namespace Four
variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [fd : FiniteDimensional 𝕜 E]

abbrev Label := Fin 4
variable (A : Label → E →L[𝕜] E)

def D : ℝ := (∑ σ : Equiv.Perm Label, ‖A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)‖) / 24
def W : ℝ := (∑ i, ∑ j, ∑ k, ∑ l, ‖A i * A j * A k * A l‖) / 256
def H : ℝ := (∑ i, ‖A i‖ ^ 4) / 4

def Comparison : Prop :=
  1024 * (W A - D A) ≥ H A - D A ∧ H A - D A ≥ 0 ∧ D A ≤ W A ∧
  (D A = W A ↔ Subsingleton E ∨
    ∃ (a : ℝ) (x : E), 0 ≤ a ∧ ‖x‖ = 1 ∧ ∀ i, ‖A i‖ = a ∧ A i x = (a : 𝕜) • x)

def Stability : Prop :=
  let ε := 1024 * (W A - D A)
  H A = 1 → ε < 1 →
    (∀ i, |‖A i‖ - 1| ≤ Real.sqrt ε) ∧
    ∃ y : E, ‖y‖ = 1 ∧ ∀ i, ‖A i y - y‖ ≤ 4 * Real.sqrt ε

end Four
