module

public import TreeSwitchZero.Saxton
public import TreeSwitchZero.Filtered
public import TreeSwitchZero.Transport
public import TreeSwitchZero.ExpansionSmall
public import TreeSwitchZero.VisibilityExamples

@[expose] public section


/-! The remaining mathematical inputs for tree switching. No import of the
challenge, whose conclusion is repeated here for a definitional check. -/
namespace TreeSwitchZero
open Matrix CensusCheck

theorem visible_of_representatives (coverage : Covers representatives)
    (localChecks : CheckedLocal representatives) : CensusVisible := by
  intro V _ _ G _ ht v A D high
  rcases lt_or_ge (Fintype.card V) 3 with small | large
  · exact small_visible G ht v small
  · exact large_visible coverage localChecks G ht v large high

theorem tree_of_reductions
    (coverage : Covers representatives)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ n) :
    let A := G.adjMatrix ℝ
    ∃ s : Fin n → ℤˣ,
      let D := diagonal (fun i => ((s i : ℤ) : ℝ))
      let B := D * A * D
      ∀ l ∈ B.charpoly.roots, ∃ x : Fin n → ℝ, B.mulVec x = l • x ∧ ∑ i, x i ≠ 0 :=
  conditional (product_of_minor permanent_minor) (expansion_of_census_visible
    (visible_of_representatives coverage Visibility.checkedLocal))
    (census_of_coverage coverage) G ht hn

end TreeSwitchZero
