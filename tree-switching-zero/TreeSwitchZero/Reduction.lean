module

public import TreeSwitchZero.Assembly
public import TreeSwitchZero.TwoCopy

@[expose] public section


/-! Conditional interface for the unweighted 2k case of Wu and Yang §1.
The algebra may depend on the matrix. No choice of labels is assumed in the target. -/

namespace TreeSwitchZero

def StrongProduct : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (A : Matrix I V ℝ),
    (∀ s : Finset I, 2 * s.card ≤ (cols A s).card) →
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℝ R) (x : V → R),
      (∀ j, x j ^ 2 = 0) ∧ ∏ i, form A x i ≠ 0

theorem saxton_of_strong (h : StrongProduct) : PaperLib.Matrix.SaxtonPermanentConjecture := by
  intro m n A ha
  obtain ⟨R, cr, alg, x, hx, hp⟩ := h (doubled A) (doubled_support A ha)
  exact descend A x hx hp

theorem conditional (h : StrongProduct) (he : TreePilot.Expansion) (hc : TreePilot.Census)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ n) :
    let A := G.adjMatrix ℝ
    ∃ s : Fin n → ℤˣ,
      let D := Matrix.diagonal (fun i => ((s i : ℤ) : ℝ))
      let B := D * A * D
      ∀ l ∈ B.charpoly.roots, ∃ x : Fin n → ℝ, B.mulVec x = l • x ∧ ∑ i, x i ≠ 0 :=
  TreePilot.tree_switching_of_inputs (saxton_of_strong h) he hc G ht hn

end TreeSwitchZero
