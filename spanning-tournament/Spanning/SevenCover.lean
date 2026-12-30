module

public import Spanning.SelectEdge

@[expose] public section
namespace Spanning

/-- In a set closed under flexible arcs, the vertices of B reached from
outside B in Y must account for the missing entries to A. -/
theorem seven_cover_at {q : Nat} {n k : Nat} {T D : Digraph n} {X Y R A B : List (Fin n)}
    (h : Strong D (2*k-1)) (m : Minimum T D) (b : Bad k T X Y) (_nr : R.Nodup)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) (na : A.Nodup) (nb : B.Nodup)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X) (mb : ∀ i, i ∈ B ↔ i ∈ R ∧ i ∈ Y)
    (la : 0 < A.length) (big : q ≤ Y.length) :
    ∃ H : List (Fin n), H.Nodup ∧ H ⊆ B ∧ (∀ i ∈ H, ∃ j ∈ Y, j ∉ B ∧ T j i) ∧
      (B.length ≥ q ∨ k + A.length ≤ H.length + X.length) := by
  obtain ⟨H,C,nh,nc,bc,mh,mc⟩ :=
    split_vertices B (fun i => ∃ j ∈ Y, j ∉ B ∧ T j i) nb
  refine ⟨H,nh,fun i hi => ((mh i).mp hi).1,fun i hi => ((mh i).mp hi).2,?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro short
  obtain ⟨P,Q,np,nq,pq,mp,mq⟩ := split_vertices Y (· ∈ B) b.ny
  have pb : P.length ≤ B.length :=
    np.length_le_of_subset fun i hi => ((mp i).mp hi).2
  have qlive : 0 < Q.length := by omega
  have ac : (A ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨na,nc,?_⟩
    intro i hi j hj eq
    subst j
    exact b.disjoint m.1 i ((ma i).mp hi).2 ((mb i).mp ((mc i).mp hj).1).2
  have inside (i) (hi : i ∈ A ++ C) : i ∈ R := by
    rcases List.mem_append.mp hi with ha | hc
    · exact ((ma i).mp ha).1
    · exact ((mb i).mp ((mc i).mp hc).1).1
  have outside (j) (hj : j ∈ Q) : j ∉ R := by
    obtain ⟨jy,notB⟩ := (mq j).mp hj
    exact fun jr => notB ((mb j).mpr ⟨jr,jy⟩)
  have dis (i) (hi : i ∈ A ++ C) : i ∉ Q := fun hq => outside i hq (inside i hi)
  have nd : ((A ++ C) ++ Q).Nodup := List.nodup_append.mpr
    ⟨ac,nq,fun i hi _j hj eq => dis i hi (eq.symm ▸ hj)⟩
  have none (j) (hj : j ∈ Q) (i) (hi : i ∈ A ++ C) : ¬ D j i := by
    intro e
    apply outside j hj
    apply closed i (inside i hi) j
    refine ⟨?_,e⟩
    obtain ⟨jy,jb⟩ := (mq j).mp hj
    rcases List.mem_append.mp hi with ha | hc
    · exact b.cross i ((ma i).mp ha).2 j jy
    · obtain ⟨ib,miss⟩ := (mc i).mp hc
      have ne : i ≠ j := fun eq => jb (eq ▸ ib)
      exact (m.1.1.2 i j ne).resolve_right fun ji => miss ⟨j,jy,jb,ji⟩
  have bound := separated (k := k) h nd (by rw [List.length_append]; omega) qlive dis none
  rw [List.length_append] at bound
  have := b.size
  omega

theorem seven_cover {n k : Nat} {T D : Digraph n} {X Y R A B : List (Fin n)}
    (h : Strong D (2*k-1)) (m : Minimum T D) (b : Bad k T X Y) (_nr : R.Nodup)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R) (na : A.Nodup) (nb : B.Nodup)
    (ma : ∀ i, i ∈ A ↔ i ∈ R ∧ i ∈ X) (mb : ∀ i, i ∈ B ↔ i ∈ R ∧ i ∈ Y)
    (la : 0 < A.length) (big : 2*k ≤ Y.length) :
    ∃ H : List (Fin n), H.Nodup ∧ H ⊆ B ∧ (∀ i ∈ H, ∃ j ∈ Y, j ∉ B ∧ T j i) ∧
      (B.length ≥ 2*k ∨ k + A.length ≤ H.length + X.length) := by
  exact seven_cover_at h m b _nr closed na nb ma mb la big

end Spanning
