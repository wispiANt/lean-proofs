module

public import Spanning.Survive
public import Spanning.Overlap

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T : Digraph n} {X Y U V : List (Fin n)} {x y : Fin n}

/-- A new small cut after reversing x → y has no surviving old source
vertex on its source side. Both overlap inequalities are needed when the
old sink is short. -/
private theorem no_intersection (t : Tournament T) (b : Bad k T X Y) (f : Floor k 5 T)
    (hk : 9 ≤ k) (a : X.length = 5) (big : k < Y.length) (hx : x ∈ X) (hy : y ∈ Y)
    (q : k = entries T Y y + 5) (c : Bad k (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (small : min U.length V.length ≤ 5) :
    ∀ i ∈ X, i ∉ U := by
  intro i ix iu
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
  have pos := List.length_pos_of_mem ((ma i).mpr ⟨ix,iu⟩)
  have first : A.length + Y.length + V.length + k ≤ n + B.length := by
    apply overlap (U := U) b f c.ny
    · change 0 < A.length ∧ A.length < 5
      omega
    intro i ix iu j jv
    exact ((c.cross i iu j jv).resolve_left (fun e => yx (e.1 ▸ ix))).1
  by_cases short : B.length < X.length
  · have second : B.length + X.length + U.length + k ≤ n + A.length := by
      apply overlap (U := V) b.dual f.dual c.nx
      · change 0 < B.length ∧ B.length < 5
        omega
      intro i iy iv j ju
      exact ((c.cross j ju i iv).resolve_left (fun e => xy (e.2 ▸ iy))).1
    omega
  omega

/-- Four members of X and the predecessors of y in Y exhaust the
new separator. Thus every old outneighbor of y in Y is in V, and every
old separator vertex beating y is in U. -/
theorem centre_overlap (t : Tournament T) (b : Bad k T X Y) (f : Floor k 5 T)
    (hk : 9 ≤ k) (a : X.length = 5) (big : k < Y.length) (hx : x ∈ X) (hy : y ∈ Y)
    (q : entries T Y y + 5 = k) (c : Bad k (flip T x y) U V)
    (hu : y ∈ U) (hv : x ∈ V) (small : min U.length V.length ≤ 5) :
    (∀ i ∈ Y, T y i → i ∈ V) ∧ (∀ i, i ∉ X → i ∉ Y → T i y → i ∈ U) := by
  have outside := no_intersection t b f hk a big hx hy q.symm c hu hv small
  let P := X.erase x
  let Q := Y.filter fun v => decide (T v y)
  have mp (i) : i ∈ P ↔ i ≠ x ∧ i ∈ X := b.nx.mem_erase_iff
  have mq (i) : i ∈ Q ↔ i ∈ Y ∧ T i y := by simp [Q]
  have np : P.Nodup := b.nx.erase x
  have nq : Q.Nodup := b.ny.filter _
  have both : (P ++ Q).Nodup := List.nodup_append.mpr
    ⟨np,nq,fun i hi j hj eq =>
      b.disjoint t i ((mp i).mp hi).2 (eq.symm ▸ ((mq j).mp hj).1)⟩
  have noU (i) (iy : i ∈ Y) (ne : i ≠ y) : i ∉ U := by
    intro iu
    exact t.2 x i (b.cross x hx i iy) ((c.cross i iu x hv).resolve_left (fun h => ne h.1)).1
  have ft := (flip_spec (D := fun _ _ => True) t (fun _ _ _ => trivial)
    (x := x) (y := y) ⟨b.cross x hx y hy,trivial⟩).1
  have nd : ((P ++ Q) ++ (U ++ V)).Nodup := by
    refine List.nodup_append.mpr ⟨both,c.nd ft,?_⟩
    intro i hi j hj eq
    subst j
    have dis : i ∉ U ∧ i ≠ x ∧ T i y := by
      rcases List.mem_append.mp hi with pi|qi
      · obtain ⟨ne,ix⟩ := (mp i).mp pi
        exact ⟨outside i ix,ne,b.cross i ix y hy⟩
      · obtain ⟨iy,iy'⟩ := (mq i).mp qi
        exact ⟨noU i iy (fun e => t.1.1 y (e ▸ iy')),
          fun e => b.disjoint t x hx (e ▸ iy),iy'⟩
    have iv := (List.mem_append.mp hj).resolve_left dis.1
    exact t.2 i y dis.2.2 ((c.cross y hu i iv).resolve_left (fun e => dis.2.1 e.2)).1
  have live (i) (ip : i ∉ P) (iq : i ∉ Q) : i ∈ U ∨ i ∈ V := by
    apply Classical.byContradiction
    intro no
    have fresh : i ∉ (P ++ Q) ++ (U ++ V) := by simp only [List.mem_append,ip,iq,no]; simp
    have all := List.nodup_cons.mpr ⟨fresh,nd⟩
    have count := all.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
    have lp : P.length = X.length - 1 := List.length_erase_of_mem hx
    change Q.length + 5 = k at q
    simp only [List.length_cons,List.length_append,List.length_finRange] at count
    have := c.size
    omega
  constructor
  · intro i iy yi
    have ix : i ∉ X := fun e => b.disjoint t i e iy
    exact (live i (fun e => ix ((mp i).mp e).2) (fun e => t.2 y i yi ((mq i).mp e).2)).resolve_left
      (noU i iy (fun e => t.1.1 y (e ▸ yi)))
  · intro i ix iy iy'
    apply (live i (fun e => ix ((mp i).mp e).2) (fun e => iy ((mq i).mp e).1)).resolve_right
    intro iv
    exact t.2 i y iy' ((c.cross y hu i iv).resolve_left (fun e => ix (e.2.symm ▸ hx))).1

end Spanning
