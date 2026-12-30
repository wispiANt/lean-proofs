module

public import Spanning.CentreOverlap

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {X Y U V : List (Fin n)} {x y z : Fin n}

/-- A vertex on a small source side has too few predecessors to be
the far endpoint of the reversed path. -/
theorem centre_degree (t : Tournament T) (b : Bad k T U V)
    (hu : U.length ≤ 5) (i) (hi : i ∈ U) : indeg T i ≤ k + 3 := by
  have bound : V.length ≤ indeg (rev T) i := by
    rw [indeg_eq_filter]
    apply b.ny.length_le_of_subset
    intro j hj
    exact List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true (b.cross i hi j hj)⟩
  have := indeg_add_rev t i
  have := b.size
  have := i.isLt
  omega

/-- Reverse x → y → z. A small obstruction cannot cross the second
reversal because of the degrees. To cross only the first it must place
z in the sink, which is impossible after reversing y → z. -/
theorem centre_double (t : Tournament T) (sub : Subgraph T D)
    (b : Bad k T X Y) (f : Floor k 5 T) (hk : 9 ≤ k) (a : X.length = 5) (big : k < Y.length)
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Y) (q : entries T Y y + 5 = k)
    (e : D y x) (arc : T y z) (back : D z y) (dy : indeg T y + k + 5 ≤ n)
    (dz : k+5 ≤ indeg T z) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ 5 → Bad k T P Q := by
  have xy := b.cross x hx y hy
  have ne : x ≠ y := fun eq => t.1.1 y (eq ▸ xy)
  have yz : y ≠ z := fun eq => t.1.1 z (eq ▸ arc)
  have zx : z ≠ x := fun eq => b.disjoint t x hx (eq ▸ hz)
  obtain ⟨t₁,s₁,tr₁,_⟩ := flip_spec t sub (x := x) (y := y) ⟨xy,e⟩
  have flex : Flex (flip T x y) D y z := ⟨.inr ⟨arc,fun h => ne h.1.symm⟩,back⟩
  obtain ⟨t₂,s₂,tr₂,_⟩ := flip_spec t₁ s₁ flex
  have balance := tr₁.trans_endpoint tr₂ (Ne.symm zx)
  have final := indeg_add_rev t₂ y
  have degz := balance.2.2.1
  have degy := balance.2.2.2 y (Ne.symm ne) yz
  have yx : flip (flip T x y) y z y x := .inr ⟨.inl ⟨rfl,rfl⟩,fun h => zx h.2.symm⟩
  refine ⟨_,t₂,s₂,fun c => t₂.2 x y (c.cross x hx y hy) yx,?_⟩
  intro U V c small
  have no : ¬ (z ∈ U ∧ y ∈ V) := by
    rintro ⟨zu,yv⟩
    by_cases us : U.length ≤ 5
    · have := centre_degree t₂ c us z zu
      omega
    · have := centre_degree (rev_tournament t₂) c.dual (by omega) y yv
      omega
  have old : Bad k (flip T x y) U V := by
    refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
    intro i iu j jv
    exact ((c.cross i iu j jv).resolve_left (fun eq => no ⟨eq.1 ▸ iu,eq.2 ▸ jv⟩)).1
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro i iu j jv
  rcases old.cross i iu j jv with ⟨rfl,rfl⟩|h
  · have zv := (centre_overlap t b f hk a big hx hy q old iu jv small).1 z hz arc
    exact False.elim (t₂.2 _ _ (c.cross _ iu z zv) (.inl ⟨rfl,rfl⟩))
  exact h.1

end Spanning
