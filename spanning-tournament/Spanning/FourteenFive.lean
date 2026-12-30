module

public import Spanning.FiveSideRepair

@[expose] public section
namespace Spanning
variable {n : Nat} {T D : Digraph n} {X Y : List (Fin n)}

/-- The new source can overlap X by one vertex, so two internal losses suffice.
This improves the charge on every exceptional head from seven to eight. -/
private theorem fourteen_counts {h u c r f j e : Nat}
    (counts : ScoreBounds 1 14 5 1 h u c r f j e) : False := by
  obtain ⟨size,lower,small,lh,ha,fl,ju,jl,zero,localBound,total⟩ := counts
  have sum := cancel_source size ha total
  clear total
  have := tangent u 14
  have := tangent (u+c) 22
  by_cases eq : r = 26
  · have ge : 2*c ≤ max ((2*14-r)*c) (c-(r-(2*14-1))) := by
      rw [eq]
      exact Nat.le_max_left _ _
    omega
  have := Nat.le_max_right ((2*14-r)*c) (c-(r-(2*14-1)))
  omega

theorem fourteen_five_low (hn : 45 ≤ n) (d : Semicomplete D) (h : Strong D 27)
    (m : Minimum T D) (b : Bad 14 T X Y) (eq : X.length = 5)
    (low : ∃ x ∈ X, indeg T x = 14) :
    ∃ x ∈ X, indeg T x = 14 ∧ ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = 15 := by
  obtain ⟨x,hx,dx⟩ := low
  have big : 27 ≤ Y.length := by have := b.size; omega
  have sub : [x] ⊆ X := by simpa
  have singleton (z) (hz : z ∈ [x]) : indeg T z = 14 := by
    simp at hz
    rwa [hz]
  obtain ⟨z,hz,hit⟩ := block_hit_at (w := 1) (k := 14) (by decide) (by omega) d h m b
    (by omega) (by omega) big (by simp) sub (by simp) singleton (by
      intro h' u c r f j e counts
      rw [eq] at counts
      exact fourteen_counts counts)
  exact ⟨z,sub hz,singleton z hz,hit⟩

theorem fourteen_uniform (hn : 45 ≤ n) (d : Semicomplete D) (h : Strong D 27)
    (m : Minimum T D) (b : Bad 14 T X Y) (f : Floor 14 5 T) (eq : X.length = 5)
    (low : ¬ ∃ x ∈ X, indeg T x = 14) :
    (∀ z, z ∉ X → z ∉ Y → ∀ x ∈ X, T z x) ∧ ∀ x ∈ X, indeg T x = 15 :=
  five_uniform_core (k := 14) (by decide) hn d h m b f eq low

theorem fourteen_five (hn : 45 ≤ n) (d : Semicomplete D) (h : Strong D 27)
    (m : Minimum T D) (b : Bad 14 T X Y) (f : Floor 14 5 T) (eq : X.length = 5)
    (low : ∃ x ∈ X, indeg T x = 14) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad 14 V X Y ∧
      ∀ P Q, Bad 14 V P Q → min P.length Q.length ≤ 5 → Bad 14 T P Q := by
  obtain ⟨x,hx,dx,y,hy,e,q,dy⟩ := fourteen_five_low hn d h m b eq low
  have arc : Flex T D x y := ⟨b.cross x hx y hy,e⟩
  obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
  have cost := transfer_potential tr
  have best : Minimum (flip T x y) D := by
    refine ⟨t,s,?_⟩
    intro U tu su
    have := m.2.2 U tu su
    omega
  have floor := floor_of_degree (k := 14) (l := 0) t
    (minimum_semidegree (k := 14) (by decide) (by omega) d h best)
  have deg := minimum_indeg (k := 14) (by decide) (by omega) d h m
  exact ⟨_,best,fun c => t.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),
    fun _ _ => stable_five (k := 14) (by decide) hn m.1 t deg floor b f eq hx hy q⟩

end Spanning
