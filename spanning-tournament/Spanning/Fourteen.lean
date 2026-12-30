module

public import Spanning.FourteenFloor
public import Spanning.SixSideUpper
public import Spanning.SixUpper

@[expose] public section
namespace Spanning
variable {n k : Nat} {T D : Digraph n}

theorem raise_six (hk : 13 ≤ k) (hi : k ≤ 17) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (f : Floor k 6 T) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 7 V := by
  apply raise_minimum d h m f
  intro H U X Y d h m b f eq
  rw [eq] at f ⊢
  by_cases low : ∃ x ∈ X, indeg U x = k
  · exact six_side_low hk hi hn d h m b f eq low
  have deg (i) (ix : i ∈ X) : k < indeg U i := by
    have := minimum_indeg (k := k) (by omega) (by omega) d h m i
    have ne : indeg U i ≠ k := fun e => low ⟨i,ix,e⟩
    omega
  exact six_side_upper hk hn d h m b f eq deg (six_upper_move hk hi hn d h m b eq deg)

theorem seventh_floor (hk : 13 ≤ k) (hi : k ≤ 14) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 7 V := by
  by_cases mid : n + 9 ≤ 4*k
  · obtain ⟨T,m,_⟩ := exists_semidegree (k := k) (by omega) (by omega) d h
    have extra := extended_degree (k := k) (l := 2) (by omega) (by omega) mid d h m
    exact ⟨T,m,floor_of_degree (k := k) (l := 2) m.1 extra⟩
  obtain ⟨T,m,f⟩ := fourteen_floor hk hi (by omega) d h
  exact raise_six hk (by omega) hn d h m f

theorem thirteen_fourteen (hk : 13 ≤ k) (hi : k ≤ 14) (hn : 2*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases short : n ≤ 2*k+6
  · exact six_orders (by omega) hn short d h
  by_cases mid : n ≤ 3*k
  · exact bangJensenJordan_interval (by omega) (by omega) (by omega) d h
  obtain ⟨T,m,f⟩ := seventh_floor hk hi (by omega) d h
  apply finish_centre (by omega) (by omega) h m.1 m.2.1
  rwa [show (k+1)/2 = 7 by omega]

end Spanning
