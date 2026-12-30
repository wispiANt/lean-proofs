module

public import Spanning.Fourteen
public import Spanning.FifteenSixteenFive
public import Spanning.SeventeenFive
public import Spanning.FiveCycle

@[expose] public section
namespace Spanning
variable {n k : Nat} {T D : Digraph n} {X Y : List (Fin n)}

private theorem seventeen_low_five (hn : 54 ≤ n) (d : Semicomplete D) (h : Strong D 33)
    (m : Minimum T D) (b : Bad 17 T X Y) (f : Floor 17 5 T) (eq : X.length = 5)
    (low : ∃ x ∈ X, indeg T x = 17) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad 17 V X Y ∧
      ∀ P Q, Bad 17 V P Q → min P.length Q.length ≤ 5 → Bad 17 T P Q := by
  rcases seventeen_five_move hn d h m b eq low with single|⟨cap,unique,move⟩
  case inr => exact five_cycle (k := 17) (by decide) hn d h m b f eq low cap unique move
  obtain ⟨x,hx,dx,y,hy,e,q,dy⟩ := single
  have arc : Flex T D x y := ⟨b.cross x hx y hy,e⟩
  obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
  have cost := transfer_potential tr
  have best : Minimum (flip T x y) D := by
    refine ⟨t,s,?_⟩
    intro U tu su
    have := m.2.2 U tu su
    omega
  have floor := floor_of_degree (k := 17) (l := 0) t
    (minimum_semidegree (k := 17) (by omega) (by omega) d h best)
  have deg := minimum_indeg (k := 17) (by omega) (by omega) d h m
  exact ⟨_,best,fun c => t.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),
    fun _ _ => stable_five (k := 17) (by omega) hn m.1 t deg floor b f eq hx hy q⟩

theorem fifth_to_seventeen (hk : 15 ≤ k) (hi : k ≤ 17) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (f : Floor k 5 T) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 6 V := by
  apply raise_minimum d h m f
  intro H U X Y d h m b f eq
  have g : Floor k 5 U := eq ▸ f
  by_cases low : ∃ x ∈ X, indeg U x = k
  · rw [eq]
    by_cases le : k ≤ 16
    · exact fifteen_sixteen_five hk le hn d h m b g eq low
    have : k = 17 := by omega
    subst k
    exact seventeen_low_five hn d h m b g eq low
  obtain ⟨uniform,same⟩ := five_uniform_core (by omega) hn d h m b g eq low
  have score (x) (hx : x ∈ X) : indeg U x = k + (X.length-3)/2 := by
    rw [same x hx,eq]
  exact uniform_repair (by omega) (by omega) d h m f b (.inr eq) uniform score
    (uniform_move (by omega) (by omega) d h m b (.inr eq) uniform score)

theorem sixth_to_seventeen (hk : 15 ≤ k) (hi : k ≤ 17) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 6 V := by
  obtain ⟨T,m,deg⟩ := exists_semidegree (k := k) (by omega) (by omega) d h
  by_cases mid : n + 5 ≤ 4*k
  · have extra := extended_degree (k := k) (l := 1) (by omega) (by omega) (by omega) d h m
    exact fifth_to_seventeen hk (by omega) hn d h m (floor_of_degree (k := k) (l := 1) m.1 extra)
  have start := floor_of_degree (k := k) (l := 0) m.1 deg
  obtain ⟨U,mu,fu⟩ := uniform_triangle (by omega) (by omega) d h m start
  obtain ⟨V,mv,fv⟩ := fourteen_four_step (by omega) hi (by omega) d h mu fu
  exact fifth_to_seventeen hk hi hn d h mv fv

theorem seven_to_seventeen (hk : 15 ≤ k) (hi : k ≤ 17) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 7 V := by
  by_cases mid : n + 9 ≤ 4*k
  · obtain ⟨T,m,_⟩ := exists_semidegree (k := k) (by omega) (by omega) d h
    have extra := extended_degree (k := k) (l := 2) (by omega) (by omega) mid d h m
    exact ⟨T,m,floor_of_degree (k := k) (l := 2) m.1 extra⟩
  obtain ⟨T,m,f⟩ := sixth_to_seventeen hk hi (by omega) d h
  exact raise_six (by omega) hi hn d h m f

end Spanning
