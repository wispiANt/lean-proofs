module

public import Spanning.EvenCentre
public import Spanning.FourthOrder
public import Spanning.TenHit
public import Spanning.TenTriangle

@[expose] public section
namespace Spanning
variable {n : Nat} {D : Digraph n}

private theorem ten_floor (hn : 32 ≤ n) (d : Semicomplete D) (h : Strong D 19) :
    ∃ V : Digraph n, Minimum V D ∧ Floor 10 5 V := by
  obtain ⟨T,m,deg⟩ := exists_semidegree (k := 10) (by decide) (by omega) d h
  by_cases mid : n ≤ 35
  · have extra := extended_degree (k := 10) (l := 1) (by decide) (by omega) (by omega) d h m
    exact ⟨T,m,floor_of_degree (k := 10) (l := 1) m.1 extra⟩
  have start := floor_of_degree (k := 10) (l := 0) m.1 deg
  obtain ⟨U,mu,fu⟩ := ten_triangle (by omega) d h m start
  apply sweep_step (k := 10) (a := 4) (by decide) (by omega) _ d h mu fu (by decide) (by decide)
  intro D T X Y L d h m b eq _ _ big nl sub ll _ low one
  exact ten_hit (by omega) d h m b eq big nl sub ll low one

theorem bangJensenJordan_ten (hn : 21 ≤ n) (d : Semicomplete D) (h : Strong D 19) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 10 := by
  by_cases short : n ≤ 23
  · exact three_orders (k := 10) (by decide) hn short d h
  by_cases four : n = 24
  · exact fourth_order (k := 10) (by decide) four d h
  by_cases mid : n ≤ 31
  · exact bangJensenJordan_interval (k := 10) (by decide) (by omega) (by omega) d h
  obtain ⟨T,m,f⟩ := ten_floor (by omega) d h
  suffices ∃ U : Digraph n, Tournament U ∧ Subgraph U D ∧ Floor 10 6 U by
    obtain ⟨U,tu,su,fu⟩ := this
    exact finish_floor h (by omega) (by omega) tu su fu (by decide)
  apply raise_floor m.1 m.2.1 f
  intro U X Y t sub floor b eq
  have size := b.size
  by_cases five : X.length = 5
  · exact even_centre t sub h floor b five (by omega)
  obtain ⟨V,tv,sv,gone,safe⟩ := even_centre (rev_tournament t) (rev_subgraph sub)
    (rev_strong h) floor.dual b.dual (by omega) (by omega)
  refine ⟨rev V,rev_tournament tv,rev_subgraph sv,fun c => gone c.dual,?_⟩
  intro A B c bound
  exact (safe B A c.dual (by rwa [Nat.min_comm])).dual

end Spanning
