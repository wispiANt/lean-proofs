module

public import TreeSwitchZero.ClassificationLow
public import TreeSwitchZero.Census

@[expose] public section


/-! Finite coverage suffices after the spectral cutoff. -/
namespace TreeSwitchZero.Classification
open CensusCheck TreePilot

/-- Coverage is needed only for trees of orders three through twenty-two. -/
def BoundedCovers (rs : List Representative) : Prop :=
  ∀ {n : ℕ}, n ≤ 22 →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsTree → 3 ≤ n →
      n + 1 < 2 * (blocks (G.adjMatrix ℝ)).card →
      ∃ r ∈ rs, ∃ e : Fin r.n ≃ Fin n, ∀ i j, G.Adj (e i) (e j) ↔ j ∈ r.N i

theorem covers_of_bounded {rs : List Representative} (h : BoundedCovers rs) : Covers rs := by
  intro n G inst ht hn hb
  have bound := cutoff G ht (by simpa only [Fintype.card_fin] using hb)
  rw [Fintype.card_fin] at bound
  exact h bound.2 G ht hn hb

end TreeSwitchZero.Classification
