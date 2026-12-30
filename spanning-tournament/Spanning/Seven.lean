module

public import Spanning.SevenHit
public import Spanning.SmallSweep

@[expose] public section
namespace Spanning
variable {n a : Nat} {T D : Digraph n}

theorem seven_step (hn : 24 ≤ n) (d : Semicomplete D) (h : Strong D 13)
    (m : Minimum T D) (f : Floor 7 a T) (lo : 3 ≤ a) (hi : a ≤ 4) :
    ∃ V : Digraph n, Minimum V D ∧ Floor 7 (a+1) V := by
  apply sweep_step (k := 7) (by decide) (by omega) _ d h m f lo hi
  intro D T X Y L d h m b _ lo hi big nl sub ll tri low _
  exact seven_hit d h m b lo hi big nl sub ll tri low

theorem bangJensenJordan_seven (hn : 15 ≤ n) (d : Semicomplete D) (h : Strong D 13) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 7 := by
  by_cases short : n ≤ 17
  · exact three_orders (k := 7) (by decide) hn short d h
  by_cases mid : n ≤ 23
  · exact bangJensenJordan_interval (k := 7) (by decide) (by omega) (by omega) d h
  obtain ⟨T,m,deg⟩ := exists_semidegree (k := 7) (by decide) hn d h
  have start := floor_of_degree (k := 7) (l := 0) m.1 deg
  obtain ⟨U,mu,fu⟩ := seven_step (by omega) d h m start (by decide) (by decide)
  obtain ⟨V,mv,fv⟩ := seven_step (by omega) d h mu fu (by decide) (by decide)
  exact finish_floor h (by omega) (by omega) mv.1 mv.2.1 fv (by decide)

end Spanning
