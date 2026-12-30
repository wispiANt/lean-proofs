module

public import Spanning.EulerExpansion
public import Spanning.EulerSchedule
public import Spanning.EulerDiagonal

@[expose] public section
namespace Spanning

theorem Euler.balanced_expansion {n k : Nat} (hk : 18 ≤ k) : Euler.BalancedExpansion n k :=
  Euler.expand_of_budget (Euler.budget_schedule (fun _ _ => Euler.budget_step)
    (fun _ => Euler.budget_diagonal) hk)

/-- The large orders of Bang-Jensen–Jordán. -/
theorem bangJensenJordan_long {n k : Nat} {D : Digraph n}
    (hk : 18 ≤ k) (hn : 3*k+1 ≤ n) (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V, Tournament V ∧ Subgraph V D ∧ Strong V k :=
  Euler.of_balanced_expansion hk hn d h (Euler.balanced_expansion hk)

end Spanning
