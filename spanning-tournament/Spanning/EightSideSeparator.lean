module

public import Spanning.EightSide

@[expose] public section
namespace Spanning.EightSide
open Classical
variable {n k : Nat} {T : Digraph n} {X Y U V : List (Fin n)} {x y z : Fin n}

/-- In a crossing of the second reversed arc, a surviving source vertex
from X constrains the number of losses from Y. With none, the remaining
two cases follow by counting the predecessors of z and y respectively. -/
theorem separator (t : Tournament T) (b : Bad k T X Y) (f : Floor k 8 T)
    (eq : X.length = 8) (xx : x ∈ X) (hy : y ∈ Y) (dy : indeg T y = k)
    (q : k-9 ≤ entries T Y y) (zx : z ∉ X) (zy : z ∉ Y)
    (outside : k + entries T X z < indeg T z) (many : 8 ≤ entries T Y z)
    (tw : Tournament (flip (flip T x y) y z)) (c : Bad k (flip (flip T x y) y z) U V)
    (zu : z ∈ U) (yv : y ∈ V) (lo : 3 ≤ U.length) (small : U.length ≤ 8) : False := by
  have size := c.size
  have yu : y ∉ U := fun h => c.disjoint tw y h yv
  have old (i) (iu : i ∈ U) (j) (jv : j ∈ V) (ok : i ≠ z ∨ j ≠ y) : T i j := by
    rcases c.cross i iu j jv with ⟨rfl,rfl⟩|⟨⟨rfl,_⟩|e,_⟩
    · exact False.elim (by simp at ok)
    · exact False.elim (yu iu)
    exact e.1
  have yx := b.dual.disjoint (rev_tournament t) y hy
  have xy := b.disjoint t x xx
  have xu : x ∉ U := by
    intro h
    have e : flip (flip T x y) y z y x := .inr ⟨.inl ⟨rfl,rfl⟩,fun e => zx (e.2 ▸ xx)⟩
    exact tw.2 _ _ e (c.cross x h y yv)
  by_cases meet : ∃ i ∈ X, i ∈ U
  · obtain ⟨i,ix,iu⟩ := meet
    let A := X.filter fun j => decide (j ∈ U)
    let B := Y.filter fun j => decide (j ∈ V)
    have ma (i) : i ∈ A ↔ i ∈ X ∧ i ∈ U := by simp [A]
    have pos := List.length_pos_of_mem ((ma i).mpr ⟨ix,iu⟩)
    have nd : (x :: A).Nodup := List.nodup_cons.mpr
      ⟨fun e => xu ((ma x).mp e).2,b.nx.filter _⟩
    have lt : A.length < X.length := nd.length_le_of_subset (by
      intro j hj
      exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ xx) (fun e => ((ma j).mp e).1))
    have bound : A.length + Y.length + V.length + k ≤ n+B.length := by
      apply overlap (U := U) b f c.ny ⟨pos,by rwa [← eq]⟩
      exact fun j jx ju l lv => old j ju l lv (.inl (fun e => zx (e ▸ jx)))
    let Q := Y.filter fun j => decide (T j z)
    have yb : y ∈ B := List.mem_filter.mpr ⟨hy,decide_eq_true yv⟩
    have nb : B.Nodup := b.ny.filter _
    have both : (Q ++ B.erase y).Nodup := by
      refine List.nodup_append.mpr ⟨b.ny.filter _,nb.erase _,?_⟩
      intro a ha j hj e
      subst a
      obtain ⟨ne,jb⟩ := nb.mem_erase_iff.mp hj
      have jv : j ∈ V := of_decide_eq_true (List.mem_filter.mp jb).2
      exact t.2 _ _ (old z zu j jv (.inr ne)) (of_decide_eq_true (List.mem_filter.mp ha).2)
    have le := both.length_le_of_subset (l₂ := Y) (fun _ e =>
      (List.mem_append.mp e).elim (fun h => (List.mem_filter.mp h).1)
        (fun h => (List.mem_filter.mp (List.mem_of_mem_erase h)).1))
    rw [List.length_append,List.length_erase_of_mem yb] at le
    change 8 ≤ Q.length at many
    omega
  by_cases other : ∃ i ∈ U, i ∈ Y
  · obtain ⟨i,iu,iy⟩ := other
    have dis (j) (jx : j ∈ X) : j ∉ V.erase y := by
      intro mem
      have jv := List.mem_of_mem_erase mem
      exact t.2 _ _ (old i iu j jv (.inl (fun e => zy (e ▸ iy)))) (b.cross j jx i iy)
    have le := six_wins_bound t b.nx (c.ny.erase y) dis z
      (fun j hj => old z zu j (List.mem_of_mem_erase hj) (.inr (c.ny.mem_erase_iff.mp hj).1))
    rw [List.length_erase_of_mem yv] at le
    have cnt : X.length ≤ entries T X z + entries (rev T) X z := by
      unfold entries
      rw [← List.length_append]
      apply b.nx.length_le_of_subset
      intro j jx
      exact List.mem_append.mpr ((t.1.2 j z (fun e => zx (e ▸ jx))).imp
        (fun e => List.mem_filter.mpr ⟨jx,decide_eq_true e⟩)
        (fun e => List.mem_filter.mpr ⟨jx,decide_eq_true e⟩))
    omega
  let Q := Y.filter fun i => decide (T i y)
  have nd : (X ++ Q).Nodup := List.nodup_append.mpr
    ⟨b.nx,b.ny.filter _,fun i ix j jq e => b.disjoint t j (e ▸ ix) (List.mem_filter.mp jq).1⟩
  have both : ((X ++ Q) ++ U.erase z).Nodup := by
    refine List.nodup_append.mpr ⟨nd,c.nx.erase _,?_⟩
    intro i hi j hj e
    subst i
    have ju := List.mem_of_mem_erase hj
    exact (List.mem_append.mp hi).elim (fun h => meet ⟨j,h,ju⟩)
      (fun h => other ⟨j,ju,(List.mem_filter.mp h).1⟩)
  have le : X.length + Q.length + (U.erase z).length ≤ indeg T y := by
    rw [indeg_eq_filter,← List.length_append,← List.length_append]
    apply both.length_le_of_subset
    intro i hi
    refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
    rcases List.mem_append.mp hi with h|h
    · exact (List.mem_append.mp h).elim (fun ix => decide_eq_true (b.cross i ix y hy))
        (fun iq => (List.mem_filter.mp iq).2)
    exact decide_eq_true (old i (List.mem_of_mem_erase h) y yv (.inl (c.nx.mem_erase_iff.mp h).1))
  rw [List.length_erase_of_mem zu] at le
  change k-9 ≤ Q.length at q
  omega

end Spanning.EightSide
