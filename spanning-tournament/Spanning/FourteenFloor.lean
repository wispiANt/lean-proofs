module

public import Spanning.FourteenFour
public import Spanning.FourCycle
public import Spanning.FourteenFive
public import Spanning.Twelve

@[expose] public section
namespace Spanning
variable {n k : Nat} {T D : Digraph n}

theorem fourteen_four_step (hk : 13 ≤ k) (hi : k ≤ 17) (hn : 4*k-4 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (f : Floor k 4 T) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 5 V := by
  apply raise_minimum d h m f
  intro H U X Y d h m b f eq
  have deg := minimum_indeg (k := k) (by omega) (by omega) d h m
  have big : 2*k ≤ Y.length := by have := b.size; omega
  obtain ⟨L,nl,sub,ll,_,low⟩ := seven_low m.1 deg b f (by omega) (by omega)
  obtain ⟨x,hx,y,hy,e,q,dy|⟨z,zx,zy,yz,xz,all⟩⟩ :=
    fourteen_four_move hk hi hn d h m b eq big nl sub ll (fun i hi => (low i hi).1)
  · have arc : Flex U H x y := ⟨b.cross x (sub hx) y hy,e⟩
    obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
    have cost := transfer_potential tr
    have dx := (low x hx).1
    have best : Minimum (flip U x y) H := by
      refine ⟨t,s,?_⟩
      intro W tw sw
      have := m.2.2 W tw sw
      omega
    exact ⟨_,best,fun c => t.2 x y (c.cross x (sub hx) y hy) (.inl ⟨rfl,rfl⟩),
      fun _ _ => small_flip m.1 b f (by omega) big nl ll sub (fun i hi => (low i hi).2.2) hx hy q dy⟩
  exact FourCycle.cycle_repair hk (by omega) d h m b f eq big nl sub ll low hx hy e q zx zy yz xz all

private theorem fifth_step (hk : 13 ≤ k) (hi : k ≤ 14) (hn : 4*k-8 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D) (f : Floor k 5 T) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 6 V := by
  by_cases le : k ≤ 13
  · exact fifth_sweep (by omega) le (by omega) d h m f
  have eqk : k = 14 := by omega
  subst k
  apply raise_minimum d h m f
  intro H U X Y d h m b f eq
  have g : Floor 14 5 U := eq ▸ f
  by_cases low : ∃ x ∈ X, indeg U x = 14
  · rw [eq]
    exact fourteen_five (by omega) d h m b g eq low
  obtain ⟨uniform,same⟩ := fourteen_uniform (by omega) d h m b g eq low
  have score (x) (hx : x ∈ X) : indeg U x = 14 + (X.length-3)/2 := by
    rw [same x hx,eq]
  exact uniform_repair (k := 14) (by decide) (by omega) d h m f b (.inr eq) uniform score
    (uniform_move (k := 14) (by decide) (by omega) d h m b (.inr eq) uniform score)

/-- For thirteen and fourteen, the minimum degree potential can be
retained while eliminating every side of size at most five. -/
theorem fourteen_floor (hk : 13 ≤ k) (hi : k ≤ 14) (hn : 4*k-8 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k 6 V := by
  obtain ⟨T,m,deg⟩ := exists_semidegree (k := k) (by omega) (by omega) d h
  by_cases mid : n + 5 ≤ 4*k
  · have extra := extended_degree (k := k) (l := 1) (by omega) (by omega) mid d h m
    exact fifth_step hk hi hn d h m (floor_of_degree (k := k) (l := 1) m.1 extra)
  have start := floor_of_degree (k := k) (l := 0) m.1 deg
  obtain ⟨U,mu,fu⟩ := uniform_triangle (k := k) (by omega) (by omega) d h m start
  obtain ⟨V,mv,fv⟩ := fourteen_four_step hk (by omega) (by omega) d h mu fu
  exact fifth_step hk hi hn d h mv fv

end Spanning
