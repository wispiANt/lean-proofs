module

public import Spanning.CutInduction
public import Spanning.FourCut
public import Spanning.Nine

@[expose] public section
namespace Spanning
variable {n : Nat} {D T : Digraph n}

/-- At least seven vertices survive. Orient the argument so that the
sink side contains at least four of them. Induction on deletion size
allows the last bridge to use connectivity after two deletions. -/
theorem optimal_four (hn : 10 ≤ n) (d : Semicomplete D)
    (h : Strong D 7) (opt : OptimalAt 4 T D) : Strong T 4 := by
  have deg := minimum_semidegree (k := 4) (by decide) (by omega) d h opt.1
  apply strong_of_exclusion (by omega) (by omega) h opt deg
  intro U H s X str best low nd sz earlier cut left right
  exact exclude_four_cut str best low nd sz earlier cut left (fun L ll => right L (by omega))

theorem bangJensenJordan_four (hn : 9 ≤ n) (d : Semicomplete D) (h : Strong D 7) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 4 := by
  by_cases eq : n = 9
  · subst n
    exact bangJensenJordan_four_nine d h
  obtain ⟨T,opt⟩ := exists_optimal_at 4 d
  exact ⟨T,opt.1.1,opt.1.2.1,optimal_four (by omega) d h opt⟩

end Spanning
