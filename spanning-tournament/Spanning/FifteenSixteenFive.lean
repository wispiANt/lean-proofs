module

public import Spanning.FiveSideRepair

@[expose] public section
namespace Spanning
variable {n k : Nat} {T D : Digraph n} {X Y : List (Fin n)}

/-- The new source can overlap X by one vertex, so two internal losses suffice.
This improves the charge on every exceptional head from seven to eight. -/
private theorem fifteen_sixteen_counts {h u c r f j e : Nat}
    (hk : 15 ≤ k) (hi : k ≤ 16) (counts : ScoreBounds 1 k 5 1 h u c r f j e) : False := by
  obtain ⟨size,lower,small,lh,ha,fl,ju,jl,zero,localBound,total⟩ := counts
  have sum := cancel_source size ha total
  clear total
  have := tangent u k
  have := tangent (u+c) (2*k-6)
  have ge : (r = 2*k-2 ∧ 2*c ≤ max ((2*k-r)*c) (c-(r-(2*k-1)))) ∨
      (2*k-1 ≤ r ∧ c-(r-(2*k-1)) ≤ max ((2*k-r)*c) (c-(r-(2*k-1)))) := by
    by_cases eq : r = 2*k-2
    · refine .inl ⟨eq,?_⟩
      rw [show 2*k-r = 2 by omega]
      exact Nat.le_max_left _ _
    exact .inr ⟨by omega,Nat.le_max_right _ _⟩
  rcases (show k = 15 ∨ k = 16 by omega) with rfl|rfl <;> rcases ge with a|a <;> omega

theorem fifteen_sixteen_five_low (hk : 15 ≤ k) (hi : k ≤ 16) (hn : 3*k+3 ≤ n) (d : Semicomplete D) (h : Strong D (2*k-1))
    (m : Minimum T D) (b : Bad k T X Y) (eq : X.length = 5)
    (low : ∃ x ∈ X, indeg T x = k) :
    ∃ x ∈ X, indeg T x = k ∧ ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = k+1 := by
  obtain ⟨x,hx,dx⟩ := low
  have big : 2*k-1 ≤ Y.length := by have := b.size; omega
  have sub : [x] ⊆ X := by simpa
  have singleton (z) (hz : z ∈ [x]) : indeg T z = k := by
    simp at hz
    rwa [hz]
  obtain ⟨z,hz,hit⟩ := block_hit_at (w := 1) (k := k) (by omega) (by omega) d h m b
    (by omega) (by omega) big (by simp) sub (by simp) singleton (by
      intro h' u c r f j e counts
      rw [eq] at counts
      exact fifteen_sixteen_counts hk hi counts)
  exact ⟨z,sub hz,singleton z hz,hit⟩

theorem fifteen_sixteen_five (hk : 15 ≤ k) (hi : k ≤ 16) (hn : 3*k+3 ≤ n) (d : Semicomplete D) (h : Strong D (2*k-1))
    (m : Minimum T D) (b : Bad k T X Y) (f : Floor k 5 T) (eq : X.length = 5)
    (low : ∃ x ∈ X, indeg T x = k) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ 5 → Bad k T P Q := by
  obtain ⟨x,hx,dx,y,hy,e,q,dy⟩ := fifteen_sixteen_five_low hk hi hn d h m b eq low
  have arc : Flex T D x y := ⟨b.cross x hx y hy,e⟩
  obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
  have cost := transfer_potential tr
  have best : Minimum (flip T x y) D := by
    refine ⟨t,s,?_⟩
    intro U tu su
    have := m.2.2 U tu su
    omega
  have floor := floor_of_degree (k := k) (l := 0) t
    (minimum_semidegree (k := k) (by omega) (by omega) d h best)
  have deg := minimum_indeg (k := k) (by omega) (by omega) d h m
  exact ⟨_,best,fun c => t.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),
    fun _ _ => stable_five (k := k) (by omega) hn m.1 t deg floor b f eq hx hy q⟩

end Spanning
