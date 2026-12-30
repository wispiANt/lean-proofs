module

public import Spanning.EulerCorrection
public import Spanning.EulerSplit

@[expose] public section
namespace Spanning.Euler

/-- The remaining local orientation problem after correcting the weights.
All pairs outside the active region are already fixed. -/
def BalancedExpansion (n k : Nat) : Prop :=
  ∀ {E : Digraph n} {P : List (Fin n)}, Semicomplete E → P.Nodup → P.length ≤ 3*k →
    (∀ i j, E i j → E j i → i ∈ P ∧ j ∈ P) →
    (∀ i ∈ P, 2*k-2 ≤ indeg E i ∧ 2*k ≤ weight E i) →
    ∃ U, Tournament U ∧ Subgraph U E ∧ Expands k ((k+1)/2) P U

theorem of_balanced_expansion {n k : Nat} {D : Digraph n}
    (hk : 18 ≤ k) (hn : 3*k+1 ≤ n) (d : Semicomplete D) (h : Strong D (2*k-1))
    (solve : BalancedExpansion n k) :
    ∃ V, Tournament V ∧ Subgraph V D ∧ Strong V k := by
  apply split_directions hk hn d h
  intro H T P sc hs t sub np size keep
  obtain ⟨E,e,eh,locality,degree⟩ := degree_correction hk hn sc hs t sub np size keep
  have active (i j) (ij : E i j) (ji : E j i) : i ∈ P ∧ j ∈ P := by
    rcases locality i j ij with old|both
    · exact ((locality j i ji).resolve_left (t.2 i j old)).symm
    exact both
  obtain ⟨U,u,su,good⟩ := solve e np size active degree
  exact ⟨U,u,fun i j a => eh i j (su i j a),fun i j a => locality i j (su i j a),good⟩

end Spanning.Euler
