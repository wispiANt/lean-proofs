module

public import Spanning.Survive
public import Spanning.Overlap

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T : Digraph n} {X Y U V L : List (Fin n)} {x y : Fin n}

/-- For a small source side the new source cannot overlap it. If the two
sides are disjoint, deleting y from the new source lets us add a second
vertex of L to the new sink, contradicting the original floor. -/
theorem small_flip_aux (t : Tournament T) (b : Bad k T X Y) (f : Floor k X.length T)
    (a : X.length ≤ 4) (big : 2*k ≤ Y.length) (nl : L.Nodup) (ll : 2 ≤ L.length)
    (sub : L ⊆ X) (low : ∀ i ∈ L, ∀ j, j ∉ X → j ∉ Y → T j i)
    (hx : x ∈ L) (hy : y ∈ Y) (q : 2 ≤ entries T Y y) (dy : indeg T y = k+1 ∨ 2 ≤ U.length)
    (c : Bad k (flip T x y) U V) (small : min U.length V.length ≤ X.length) :
    Bad k T U V := by
  have xx := sub hx
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro u hu v hv
  rcases c.cross u hu v hv with ⟨uy,vx⟩|old
  case inr => exact old.1
  exfalso
  subst u v
  let A := X.filter (fun i => decide (i ∈ U))
  let B := Y.filter (fun i => decide (i ∈ V))
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x xx y hy,trivial⟩).1
  have xu : x ∉ U := fun h => c.disjoint ft x h hv
  have xy := b.disjoint t x xx
  have yx := b.dual.disjoint (rev_tournament t) y hy
  have ma (i) : i ∈ A ↔ i ∈ X ∧ i ∈ U := by simp [A]
  have mb (i) : i ∈ B ↔ i ∈ Y ∧ i ∈ V := by simp [B]
  have na : (x :: A).Nodup := List.nodup_cons.mpr
    ⟨fun h => xu ((ma x).mp h).2,b.nx.filter _⟩
  have nb : (x :: B).Nodup := List.nodup_cons.mpr
    ⟨fun h => xy ((mb x).mp h).1,b.ny.filter _⟩
  have ax : A.length < X.length := na.length_le_of_subset (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact xx
    · exact ((ma i).mp e).1)
  have bv : B.length < V.length := nb.length_le_of_subset (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact hv
    · exact ((mb i).mp e).2)
  have bounds : X.length + entries T Y y ≤ A.length + k ∧
      B.length + entries T Y y + 1 ≤ Y.length ∧
      Y.length + entries (rev T) X x ≤ B.length + k :=
    survive t b xx hy c hu hv
  have size := b.size
  have size' := c.size
  have outside (i) (iu : i ∈ U) : i ∉ X := by
    intro ix
    have pos := List.length_pos_of_mem ((ma i).mpr ⟨ix,iu⟩)
    have first : A.length + Y.length + V.length + k ≤ n + B.length := by
      apply overlap (U := U) b f c.ny ⟨pos,ax⟩
      intro j jx ju l lv
      exact ((c.cross j ju l lv).resolve_left (fun e => yx (e.1 ▸ jx))).1
    by_cases short : B.length < X.length
    · have second : B.length + X.length + U.length + k ≤ n + A.length := by
        apply overlap (U := V) b.dual f.dual c.nx
        · change 0 < B.length ∧ B.length < X.length
          omega
        intro j jy jv l lu
        exact ((c.cross l lu j jv).resolve_left (fun e => xy (e.2 ▸ jy))).1
      omega
    omega
  have empty : A.length = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos pos
    exact outside i ((ma i).mp hi).2 ((ma i).mp hi).1
  have upper : U.length ≤ X.length := by omega
  have lower : 2 ≤ U.length := by
    have tr := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
      (x := x) (y := y) ⟨b.cross x xx y hy,trivial⟩).2.2.1
    have newDeg := tr.2.2.1
    have bal := indeg_add_rev ft y
    have count : V.length ≤ indeg (rev (flip T x y)) y := by
      rw [indeg_eq_filter]
      apply c.ny.length_le_of_subset
      intro j jv
      exact List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true (c.cross y hu j jv)⟩
    omega
  obtain ⟨i,il,ne⟩ : ∃ i ∈ L, i ≠ x := by
    apply Classical.byContradiction
    intro no
    have one : L ⊆ [x] := fun i hi =>
      List.mem_singleton.mpr (Classical.byContradiction fun e => no ⟨i,hi,e⟩)
    have := nl.length_le_of_subset one
    simp at this
    omega
  have iv : i ∉ V := by
    intro h
    rcases c.cross y hu i h with e|e
    · exact ne e.2
    · exact t.2 i y (b.cross i (sub il) y hy) e.1
  have len := List.length_erase_of_mem hu
  have old : Bad k T (U.erase y) (i :: V) := by
    refine ⟨c.nx.erase _,List.nodup_cons.mpr ⟨iv,c.ny⟩,by omega,by simp,
      by rw [List.length_cons]; omega,?_⟩
    intro j hj l hl
    obtain ⟨jy,ju⟩ := c.nx.mem_erase_iff.mp hj
    have oldArc (v) (vv : v ∈ V) : T j v :=
      ((c.cross j ju v vv).resolve_left (fun e => jy e.1)).1
    rcases List.mem_cons.mp hl with rfl|lv
    · exact low _ il j (outside j ju) (fun jY => t.2 x j (b.cross x xx j jY) (oldArc x hv))
    · exact oldArc l lv
  have := (f _ _ old).1
  omega

theorem small_flip (t : Tournament T) (b : Bad k T X Y) (f : Floor k X.length T)
    (a : X.length ≤ 4) (big : 2*k ≤ Y.length) (nl : L.Nodup) (ll : 2 ≤ L.length)
    (sub : L ⊆ X) (low : ∀ i ∈ L, ∀ j, j ∉ X → j ∉ Y → T j i)
    (hx : x ∈ L) (hy : y ∈ Y) (q : 2 ≤ entries T Y y) (dy : indeg T y = k+1)
    (c : Bad k (flip T x y) U V) (small : min U.length V.length ≤ X.length) :
    Bad k T U V := by
  exact small_flip_aux t b f a big nl ll sub low hx hy q (.inl dy) c small

end Spanning
