module

public import Spanning.Sixteen
public import Spanning.EightSideFinish

@[expose] public section
namespace Spanning

theorem bangJensenJordan_seventeen {n : Nat} {D : Digraph n} (hn : 35 ≤ n)
    (d : Semicomplete D) (h : Strong D 33) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Strong V 17 := by
  by_cases mid : n ≤ 51
  · exact through_middle (k := 17) (by decide) (by decide) hn mid d h
  obtain ⟨T,t,s,f⟩ := eighth_floor (k := 17) (by decide) (by decide) (by omega) d h
  exact finish_eight (by omega) d h t s f

end Spanning
