module

public import Spanning.SixSideArithmetic
public import Spanning.SixSideCross

@[expose] public section
namespace Spanning
variable {n k : Nat} {T D : Digraph n} {X Y : List (Fin n)} {x y : Fin n}

theorem SixSide.single (hk : 13 ≤ k) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (f : Floor k 6 T) (eq : X.length = 6)
    (hx : x ∈ X) (hy : y ∈ Y) (e : D y x) (dy : indeg T y = indeg T x + 1)
    (q : 3 ≤ entries T Y y ∨ (1 ≤ entries T Y y ∧ ∀ i ∈ X, k < indeg T i)) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ 6 → Bad k T P Q := by
  have arc : Flex T D x y := ⟨b.cross x hx y hy,e⟩
  obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
  have cost := transfer_potential tr
  have best : Minimum (flip T x y) D := by
    refine ⟨t,s,?_⟩
    intro U tu su
    have := m.2.2 U tu su
    omega
  have dw := minimum_semidegree (k := k) (by omega) (by omega) d h best
  have floor := floor_of_degree (k := k) (l := 0) t dw
  have deg := minimum_indeg (k := k) (by omega) (by omega) d h m
  refine ⟨_,best,fun c => t.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),?_⟩
  intro P Q c small
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro i hi j hj
  rcases c.cross i hi j hj with ⟨rfl,rfl⟩|old
  · apply False.elim
    apply SixSide.cross hk hn m.1 deg b f eq hx hy c hi hj (floor _ _ c).1 small
    exact q.imp_left fun p => ⟨p,fun v => (dw v).1,floor⟩
  exact old.1

theorem six_side_low (hk : 13 ≤ k) (hi : k ≤ 17) (hn : 3*k+1 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (f : Floor k 6 T) (eq : X.length = 6)
    (low : ∃ x ∈ X, indeg T x = k) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ 6 → Bad k T P Q := by
  obtain ⟨x,hx,dx⟩ := low
  have big := (six_side_order hk hn d h m b eq).2
  have sub : [x] ⊆ X := by simpa
  have singleton (z) (hz : z ∈ [x]) : indeg T z = k := by
    simp at hz
    rwa [hz]
  obtain ⟨z,hz,y,hy,e,q,dy⟩ := block_hit_at (w := 2) (by omega) (by omega) d h m b
    (by omega) (by omega) big (by simp) sub (by simp) singleton (by
      intro a u c r f j e counts
      rw [eq] at counts
      exact SixSide.low_arithmetic hk hi (by simp) counts)
  exact SixSide.single hk hn d h m b f eq (sub hz) hy e (by rw [singleton _ hz,dy]) (.inl q)

end Spanning
