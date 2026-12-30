module

public import Spanning.SixSideSeparator
public import Spanning.FiveSideRepair

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y : List (Fin n)}

/-- At most one low vertex leaves just one extra internal win for X.
The five-side version of the triangle reversal uses that stronger cap. -/
theorem five_cycle (hk : 13 ≤ k) (hn : 3*k+3 ≤ n)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (m : Minimum T D)
    (b : Bad k T X Y) (f : Floor k 5 T) (eq : X.length = 5)
    (low : ∃ a ∈ X, indeg T a = k)
    (cap : ∀ i ∈ X, indeg T i ≤ k+1)
    (unique : ∀ i ∈ X, ∀ j ∈ X, indeg T i = k → indeg T j = k → i = j)
    (move : ∃ x ∈ X, (∀ j, j ∉ X → j ∉ Y → T j x) ∧
      ∃ y ∈ Y, D y x ∧ 6 ≤ entries T Y y ∧ indeg T y ≤ k+1 ∧
        ∃ z, z ∉ X ∧ z ∉ Y ∧ (∀ i ∈ X, T z i) ∧ Flex T D y z ∧ D x z ∧ indeg T z = k+1) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ 5 → Bad k T P Q := by
  obtain ⟨x,hx,clean,y,hy,e,q,dy,z,zx,zy,beats,yz,xz,dz⟩ := move
  have dx := cap x hx
  have arc : Flex T D x y := ⟨b.cross x hx y hy,e⟩
  obtain ⟨W,mw,same,yx,wx,wz,arcs⟩ := Ten.cycle_move m arc yz ⟨beats x hx,xz⟩
  have dt := minimum_indeg (k := k) (by omega) (by omega) d h m
  have p : SixSide.Cycle k T W X Y x y z :=
    ⟨m.1,mw.1,b,by rwa [eq],hx,hy,zx,zy,clean,beats,dt,same,yx,wx,wz,arcs⟩
  have dw := minimum_semidegree (k := k) (by omega) (by omega) d h mw
  have floor := floor_of_degree (k := k) (l := 0) mw.1 dw
  obtain ⟨t₁,_,_,_⟩ := flip_spec m.1 m.2.1 arc
  have deg : ∃ a, ∀ i ∈ X, i ≠ a → k < indeg T i := by
    obtain ⟨a,ha,da⟩ := low
    exact ⟨a,fun i hi ne => Nat.lt_of_le_of_ne (dt i)
      (fun eq => ne (unique i hi a ha eq.symm da))⟩
  refine ⟨_,mw,fun c => mw.1.2 x y (c.cross x hx y hy) yx,?_⟩
  intro U V c small
  have large := (floor _ _ c).1
  have short (i) (hi : i ∈ V) (le : indeg T i ≤ k+3) : U.length ≤ 5 := by
    have bound : U.length ≤ indeg W i := by
      rw [indeg_eq_filter]
      apply c.nx.length_le_of_subset
      intro j hj
      exact List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true (c.cross _ hj _ hi)⟩
    rw [same] at bound
    have := c.size
    omega
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro i hi j hj
  rcases arcs i j (c.cross i hi j hj) with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact old
  · exfalso
    have xu : j ∉ U := fun e => c.disjoint mw.1 j e hj
    have yv := c.disjoint mw.1 i hi
    have cut : Bad k (flip T j i) U V := by
      refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
      intro a au v vv
      rcases arcs a v (c.cross a au v vv) with e|e|e|e
      · exact .inr ⟨e,fun r => xu (r.1 ▸ au)⟩
      · exact .inl e
      · exact False.elim (xu (e.1 ▸ au))
      · exact False.elim (yv (e.2 ▸ vv))
    have old := stable_five_local (by omega) hn m.1 t₁ dt large b f eq hx hy (by omega) cut small
    exact m.1.2 _ _ (b.cross j hx i hy) (old.cross i hi j hj)
  · exact False.elim (p.tail (.inr ⟨eq,deg⟩) c large (by rw [eq]; exact short j hj (by omega)) hi hj)
  · exact False.elim (p.separator (.inr ⟨eq,dz⟩) c large (by rw [eq]; exact short j hj (by omega)) hi hj)

end Spanning
