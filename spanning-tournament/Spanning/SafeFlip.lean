module

public import Spanning.Survive
public import Spanning.Overlap

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

/-- A flip with these two internal scores cannot create a bad partition
whose smaller side has size at most the old minimum. -/
theorem safe_flip (t : Tournament T) (b : Bad k T X Y) (f : Floor k X.length T)
    (hx : x ∈ X) (hy : y ∈ Y) (p : k < Y.length + entries (rev T) X x)
    (q : k < X.length + entries T Y y)
    (extra : k ≤ 2 * entries T Y y + 1 ∨ Y.length ≤ X.length + entries T Y y)
    (c : Bad k (flip T x y) U V) (small : min U.length V.length ≤ X.length) :
    Bad k T U V := by
  refine ⟨c.nx,c.ny,c.lx,c.ly,c.size,?_⟩
  intro u hu v hv
  rcases c.cross u hu v hv with ⟨uy,vx⟩|old
  case inr => exact old.1
  exfalso
  subst u v
  let A := X.filter (fun i => decide (i ∈ U))
  let B := Y.filter (fun i => decide (i ∈ V))
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x hx y hy,trivial⟩).1
  have xu : x ∉ U := fun h => c.disjoint ft x h hv
  have xy := b.disjoint t x hx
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
    · exact hx
    · exact ((ma i).mp e).1)
  have bv : B.length < V.length := nb.length_le_of_subset (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact hv
    · exact ((mb i).mp e).2)
  have bounds : X.length + entries T Y y ≤ A.length + k ∧
      B.length + entries T Y y + 1 ≤ Y.length ∧
      Y.length + entries (rev T) X x ≤ B.length + k :=
    survive t b hx hy c hu hv
  have size := b.size
  have size' := c.size
  have first : A.length + Y.length + V.length + k ≤ n + B.length := by
    apply overlap (U := U) b f c.ny
    · change 0 < A.length ∧ A.length < X.length
      omega
    intro i ix iu j jv
    exact ((c.cross i iu j jv).resolve_left (fun e => yx (e.1 ▸ ix))).1
  by_cases short : B.length < X.length
  · have second : B.length + X.length + U.length + k ≤ n + A.length := by
      apply overlap (U := V) b.dual f.dual c.nx
      · change 0 < B.length ∧ B.length < X.length
        omega
      intro i iy iv j ju
      exact ((c.cross j ju i iv).resolve_left (fun e => xy (e.2 ▸ iy))).1
    omega
  omega

end Spanning
