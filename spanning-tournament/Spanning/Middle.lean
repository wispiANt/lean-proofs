module

public import Spanning.Descent
public import Spanning.DegreeFloor
public import Spanning.MiddleDegree

@[expose] public section
namespace Spanning
variable {n k : Nat} {D : Digraph n}

/-- The sharp connectivity threshold on the middle interval, including
up to three orders past 3k according to the residue of k modulo four. -/
theorem bangJensenJordan_interval (hk : 1 ≤ k) (lo : 5*k ≤ 2*n)
    (hi : n + 4*((k-1)/4) + 1 ≤ 4*k) (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  obtain ⟨T,m⟩ := exists_minimum d
  have bound := extended_degree (l := (k-1)/4) (by omega) (by omega) hi d h m
  exact finish_floor h lo (by omega) m.1 m.2.1 (floor_of_degree m.1 bound) (by omega)

theorem bangJensenJordan_middle (hk : 1 ≤ k) (lo : 5*k ≤ 2*n)
    (hi : n ≤ 3*k) (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k :=
  bangJensenJordan_interval hk lo (by omega) d h

end Spanning
