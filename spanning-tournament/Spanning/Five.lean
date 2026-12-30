module

public import Spanning.FiveSmall
public import Spanning.FiveCut

@[expose] public section
namespace Spanning
variable {n : Nat} {D T : Digraph n}

theorem optimal_five (hn : 14 ≤ n) (d : Semicomplete D)
    (h : Strong D 9) (opt : OptimalAt 5 T D) : Strong T 5 := by
  have deg := minimum_semidegree (k := 5) (by decide) (by omega) d h opt.1
  apply strong_of_exclusion (by omega) (by omega) h opt deg
  intro U H s X str best low nd sz earlier cut left right
  exact exclude_five_cut hn str best low nd sz earlier cut left (fun L ll => right L (by omega))

theorem bangJensenJordan_five (hn : 11 ≤ n) (d : Semicomplete D) (h : Strong D 9) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 5 := by
  by_cases small : n ≤ 13
  · exact five_small hn small d h
  obtain ⟨T,opt⟩ := exists_optimal_at 5 d
  exact ⟨T,opt.1.1,opt.1.2.1,optimal_five (by omega) d h opt⟩

end Spanning
