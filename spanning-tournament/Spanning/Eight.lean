module

public import Spanning.EightHit
public import Spanning.SmallSweep

@[expose] public section
namespace Spanning
variable {n a : Nat} {T D : Digraph n}

theorem eight_step (hn : 28 ≤ n) (d : Semicomplete D) (h : Strong D 15)
    (m : Minimum T D) (f : Floor 8 a T) (lo : 3 ≤ a) (hi : a ≤ 4) :
    ∃ V : Digraph n, Minimum V D ∧ Floor 8 (a+1) V := by
  apply sweep_step (k := 8) (by decide) (by omega) _ d h m f lo hi
  intro D T X Y L d h m b _ lo hi big nl sub ll tri low one
  exact eight_hit hn d h m b lo hi big nl sub ll tri low one

theorem bangJensenJordan_eight (hn : 17 ≤ n) (d : Semicomplete D) (h : Strong D 15) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 8 := by
  by_cases short : n ≤ 19
  · exact three_orders (k := 8) (by decide) hn short d h
  by_cases mid : n ≤ 27
  · exact bangJensenJordan_interval (k := 8) (by decide) (by omega) (by omega) d h
  obtain ⟨T,m,deg⟩ := exists_semidegree (k := 8) (by decide) hn d h
  have start := floor_of_degree (k := 8) (l := 0) m.1 deg
  obtain ⟨U,mu,fu⟩ := eight_step (by omega) d h m start (by decide) (by decide)
  obtain ⟨V,mv,fv⟩ := eight_step (by omega) d h mu fu (by decide) (by decide)
  exact finish_floor h (by omega) (by omega) mv.1 mv.2.1 fv (by decide)

end Spanning
