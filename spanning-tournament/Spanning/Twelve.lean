module

public import Spanning.UniformSweep
public import Spanning.GeneralCentre
public import Spanning.FiveSideRepair
public import Spanning.SixOrders

@[expose] public section
namespace Spanning
variable {n k : Nat} {T D : Digraph n}

theorem fifth_sweep (hk : 11 ≤ k) (hi : k ≤ 13) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (f : Floor k 5 T) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 6 V := by
  apply raise_minimum d h m f
  intro H U X Y d h m b f eq
  have g : Floor k 5 U := eq ▸ f
  by_cases low : ∃ x ∈ X, indeg U x = k
  · rw [eq]
    exact five_side_repair hk hi hn d h m b g eq low
  obtain ⟨uniform,same⟩ := five_uniform hk hi hn d h m b g eq low
  have score (x) (hx : x ∈ X) : indeg U x = k + (X.length-3)/2 := by
    rw [same x hx,eq]
  exact uniform_repair hk (by omega) d h m f b (.inr eq) uniform score
    (uniform_move hk (by omega) d h m b (.inr eq) uniform score)

theorem sixth_floor (hk : 11 ≤ k) (hi : k ≤ 12) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 6 V := by
  obtain ⟨T,m,deg⟩ := exists_semidegree (k := k) (by omega) (by omega) d h
  by_cases mid : n + 5 ≤ 4*k
  · have extra := extended_degree (k := k) (l := 1) (by omega) (by omega) (by omega) d h m
    exact fifth_sweep hk (by omega) hn d h m (floor_of_degree (k := k) (l := 1) m.1 extra)
  have start := floor_of_degree (k := k) (l := 0) m.1 deg
  obtain ⟨U,mu,fu⟩ := uniform_triangle hk (by omega) d h m start
  have hit : SmallHit n k 4 := by
    intro D T X Y L d h m b eq _ _ big nl sub ll _ low _
    exact four_side_low hk hi (by omega) d h m b eq big nl sub ll low
  obtain ⟨V,mv,fv⟩ := sweep_step (by omega) hn hit d h mu fu (by decide) (by decide)
  exact fifth_sweep hk (by omega) hn d h mv fv

theorem eleven_twelve (hk : 11 ≤ k) (hi : k ≤ 12) (hn : 2*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  by_cases short : n ≤ 2*k+6
  · exact six_orders (by omega) hn short d h
  by_cases mid : n + 4*((k-1)/4) + 1 ≤ 4*k
  · exact bangJensenJordan_interval (by omega) (by omega) mid d h
  obtain ⟨T,m,f⟩ := sixth_floor hk hi (by omega) d h
  apply finish_centre hk (by omega) h m.1 m.2.1
  rwa [show (k+1)/2 = 6 by omega]

end Spanning
