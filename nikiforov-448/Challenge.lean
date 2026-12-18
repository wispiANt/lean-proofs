module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

section
/-! Nikiforov, Beyond graph energy, §4.5.2, Conjecture 4.48. -/
open SimpleGraph
open scoped Classical
noncomputable section
namespace Nikiforov

variable {n r : ℕ} {p : ℝ}

/-- Real adjacency eigenvalues indexed with multiplicity. -/
def energy (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i, |(G.isHermitian_adjMatrix ℝ).eigenvalues i| ^ p

/-- Schatten p-norm in the real symmetric spectral convention. -/
def schatten (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  energy p G ^ p⁻¹

def UniqueMaximum (F : SimpleGraph (Fin n) → ℝ) (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  F G ≤ F (turanGraph n r) ∧ (F G = F (turanGraph n r) ↔ Nonempty (G ≃g turanGraph n r))

/-- Full colorable target, including orders not divisible by r. -/
def Conjecture448 : Prop :=
  ∀ {n r : ℕ} {p : ℝ}, 2 ≤ r → r ≤ n → 2 < p →
    ∀ G : SimpleGraph (Fin n), G.Colorable r → UniqueMaximum (schatten p) r G

end Nikiforov
end
end

namespace Nikiforov

/-- Nikiforov, Beyond graph energy, Conjecture 4.48. -/
theorem conjecture448 : Conjecture448 :=
  by sorry

end Nikiforov
