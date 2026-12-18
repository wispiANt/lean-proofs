module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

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

/-- Separate forbidden-clique target. -/
def CliqueFreeTarget : Prop :=
  ∀ {n r : ℕ} {p : ℝ}, 2 ≤ r → r ≤ n → 3 ≤ p →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree (r+1) → UniqueMaximum (schatten p) r G

theorem energy_nonneg (p : ℝ) (G : SimpleGraph (Fin n)) : 0 ≤ energy p G :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem norm_iff_energy (hp : 0 < p) (G : SimpleGraph (Fin n)) :
    UniqueMaximum (schatten p) r G ↔ UniqueMaximum (energy p) r G := by
  unfold UniqueMaximum schatten
  rw [Real.rpow_le_rpow_iff (energy_nonneg p G) (energy_nonneg p _) (inv_pos.mpr hp),
    Real.rpow_left_inj (energy_nonneg p G) (energy_nonneg p _) (inv_pos.mpr hp).ne']

end Nikiforov
