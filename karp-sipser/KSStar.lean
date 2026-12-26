module

public import KSDeficit

@[expose] public section

/-! Monotonicity of exposability under deleting rows or columns.
Deletion keeps labels, replacing the corresponding vertices by isolates.
The proof uncrosses tight Hall sets, so allows a whole batch of deletions. -/
namespace KS
open Finset
variable {L R : Type} [Fintype L] [Fintype R]

private theorem uncross [DecidableEq R] (E H : L → R → Prop) (I U : Finset L)
    (size : I.card + U.card = (D E).card + (D H).card)
    (union : nbr E I ∪ nbr H U ⊆ nbr E (D E) ∪ nbr H (D H))
    (inter : nbr E I ∩ nbr H U ⊆ nbr E (D E) ∩ nbr H (D H)) :
    D E ⊆ I := by
  have count := Nat.add_le_add (card_le_card union) (card_le_card inter)
  rw [card_union_add_card_inter,card_union_add_card_inter] at count
  apply D_subset_tight
  have a := hallBound E I
  have b := hallBound H U
  have c := deficit E
  have d := deficit H
  omega

/-- Deleting any columns can only enlarge the set of exposable rows. -/
theorem D_delete_cols (E : L → R → Prop) (keep : R → Prop) :
    D E ⊆ D (fun i j => E i j ∧ keep j) := by
  classical
  let H := fun i j => E i j ∧ keep j
  have sub : D E ⊆ D E ∩ D H := by
    apply uncross E H _ (D E ∪ D H)
    · rw [Nat.add_comm,card_union_add_card_inter]
    · intro v hv
      rcases mem_union.mp hv with a | b
      · obtain ⟨x,hx,e⟩ := mem_nbr.mp a
        exact mem_union_left _ (mem_nbr.mpr ⟨x,(mem_inter.mp hx).1,e⟩)
      · obtain ⟨x,hx,e⟩ := mem_nbr.mp b
        rcases mem_union.mp hx with m | m
        · exact mem_union_left _ (mem_nbr.mpr ⟨x,m,e.1⟩)
        · exact mem_union_right _ (mem_nbr.mpr ⟨x,m,e⟩)
    · intro v hv
      obtain ⟨a,b⟩ := mem_inter.mp hv
      obtain ⟨x,hx,e⟩ := mem_nbr.mp a
      obtain ⟨_,_,f⟩ := mem_nbr.mp b
      obtain ⟨xe,xh⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_nbr.mpr ⟨x,xe,e⟩,mem_nbr.mpr ⟨x,xh,e,f.2⟩⟩
  exact fun _ h => (mem_inter.mp (sub h)).2

/-- A retained row exposable after row deletion was already exposable. -/
theorem D_delete_rows (E : L → R → Prop) (keep : L → Prop) :
    ∀ x ∈ D (fun i j => E i j ∧ keep i), keep x → x ∈ D E := by
  classical
  let H := fun i j => E i j ∧ keep i
  let S := (D H).filter keep
  have sub : D H ⊆ D H \ (S \ D E) := by
    apply uncross H E _ (S ∪ D E)
    · have a := card_sdiff_add_card_eq_card
        (show S \ D E ⊆ D H from fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).1)
      have b := card_sdiff_add_card S (D E)
      omega
    · intro v hv
      rcases mem_union.mp hv with a | b
      · obtain ⟨x,hx,e⟩ := mem_nbr.mp a
        exact mem_union_left _ (mem_nbr.mpr ⟨x,(mem_sdiff.mp hx).1,e⟩)
      · obtain ⟨x,hx,e⟩ := mem_nbr.mp b
        rcases mem_union.mp hx with m | m
        · obtain ⟨xh,k⟩ := mem_filter.mp m
          exact mem_union_left _ (mem_nbr.mpr ⟨x,xh,e,k⟩)
        · exact mem_union_right _ (mem_nbr.mpr ⟨x,m,e⟩)
    · intro v hv
      obtain ⟨x,hx,e⟩ := mem_nbr.mp (mem_inter.mp hv).1
      obtain ⟨xh,hout⟩ := mem_sdiff.mp hx
      have xe : x ∈ D E := by
        by_contra ne
        exact hout (mem_sdiff.mpr ⟨mem_filter.mpr ⟨xh,e.2⟩,ne⟩)
      exact mem_inter.mpr ⟨mem_nbr.mpr ⟨x,xh,e⟩,mem_nbr.mpr ⟨x,xe,e.1⟩⟩
  intro x hx k
  by_contra ne
  exact (mem_sdiff.mp (sub hx)).2 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx,k⟩,ne⟩)

#print axioms D_delete_cols
#print axioms D_delete_rows

/-- Isolate the column v, retaining all vertex labels. -/
def dropCol (E : L → R → Prop) (v : R) (i : L) (j : R) := E i j ∧ j ≠ v

def Hit (E : L → R → Prop) (v : R) :=
  ∃ x, E x v ∧ Exposed (dropCol E v) x

def Compatible (E : L → R → Prop) (x y : L) :=
  ∃ M, Matching E M ∧ M.card = nu E ∧ ∀ e ∈ M, e.1 ≠ x ∧ e.1 ≠ y

variable {E : L → R → Prop} {v : R} {M : Finset (L × R)}

omit [Fintype L] [Fintype R] in
theorem Matching.restoreCol (h : Matching (dropCol E v) M) : Matching E M :=
  ⟨fun a ha => (h.edge a ha).1,h.left,h.right⟩

omit [Fintype L] [Fintype R] in
private theorem add_col {x : L} (h : Matching (dropCol E v) M)
    (free : ∀ a ∈ M, a.1 ≠ x) (e : E x v) [DecidableEq L] [DecidableEq R] :
    Matching E (insert (x,v) M) ∧ (insert (x,v) M).card = M.card + 1 :=
  ⟨h.restoreCol.addFree e free (fun a ha => (h.edge a ha).2),
   card_insert_of_notMem (fun ha => free _ ha rfl)⟩

/-- Isolating v gives either the same matching size or a matching smaller by one. -/
theorem nu_dropCol (E : L → R → Prop) (v : R) :
    nu (dropCol E v) ≤ nu E ∧ nu E ≤ nu (dropCol E v) + 1 := by
  classical
  obtain ⟨M,h,n⟩ := maximum (dropCol E v)
  refine ⟨n ▸ h.restoreCol.le_nu,?_⟩
  obtain ⟨N,m,s⟩ := maximum E
  have b : Matching (dropCol E v) (N.filter (fun a => a.2 ≠ v)) := by
    constructor
    · exact fun a ha => ⟨m.edge a (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    · exact fun a ha b hb => m.left _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
    · exact fun a ha b hb => m.right _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
  have d : (N.filter (fun a => ¬a.2 ≠ v)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨a',ea⟩ := mem_filter.mp ha
    obtain ⟨b',eb⟩ := mem_filter.mp hb
    exact m.right _ a' _ b' ((not_not.mp ea).trans (not_not.mp eb).symm)
  have c := card_filter_add_card_filter_not (s := N) (fun a => a.2 ≠ v)
  exact s ▸ (c.symm.le.trans (Nat.add_le_add b.le_nu d))

/-- Every maximum matching after a successful star increment uses v.
Deleting that edge leaves a maximum matching of the baseline graph. -/
theorem delete_col_edge (h : Matching E M) (size : M.card = nu E)
    (lt : nu (dropCol E v) < nu E) :
    ∃ x, (x,v) ∈ M ∧ ∃ N, Matching (dropCol E v) N ∧ N.card = nu (dropCol E v) ∧
      (∀ a ∈ N, a.1 ≠ x) ∧ N ⊆ M := by
  classical
  have used : ∃ x, (x,v) ∈ M := by
    by_contra unused
    have m : Matching (dropCol E v) M := by
      refine ⟨?_, h.left, h.right⟩
      intro a ha
      refine ⟨h.edge a ha,?_⟩
      rintro eq
      exact unused ⟨a.1,by rw [← eq]; exact ha⟩
    exact lt.not_ge (size ▸ m.le_nu)
  obtain ⟨x,hx⟩ := used
  have sub := erase_subset (x,v) M
  refine ⟨x,hx,M.erase (x,v),⟨?_,?_,?_⟩,?_,?_,sub⟩
  · exact fun a ha => ⟨h.edge _ (sub ha),
      fun eq => (mem_erase.mp ha).1 (h.right _ (sub ha) _ hx eq)⟩
  · exact fun a ha b hb => h.left a (sub ha) b (sub hb)
  · exact fun a ha b hb => h.right a (sub ha) b (sub hb)
  · have := (nu_dropCol E v).2
    have := card_erase_add_one hx
    omega
  · exact fun a ha eq => (mem_erase.mp ha).1 (h.left _ (sub ha) _ hx eq)

theorem hit_iff_increment (E : L → R → Prop) (v : R) :
    Hit E v ↔ nu E = nu (dropCol E v) + 1 := by
  classical
  constructor
  · rintro ⟨x,e,N,n,s,f⟩
    obtain ⟨m,d⟩ := add_col n f e
    have b := m.le_nu
    rw [d,s] at b
    exact Nat.le_antisymm (nu_dropCol E v).2 b
  · intro inc
    obtain ⟨N,n,s⟩ := maximum E
    obtain ⟨x,hx,M,m,z,f,_⟩ := delete_col_edge (v := v) n s (by omega)
    exact ⟨x,n.edge _ hx,M,m,z,f⟩

theorem col_free_iff_no_hit (E : L → R → Prop) (v : R) :
    (∃ M, Matching E M ∧ M.card = nu E ∧ ∀ e ∈ M, e.2 ≠ v) ↔ ¬Hit E v := by
  rw [hit_iff_increment]
  constructor
  · rintro ⟨M,m,s,f⟩
    have n : Matching (dropCol E v) M :=
      ⟨fun a ha => ⟨m.edge _ ha,f _ ha⟩,m.left,m.right⟩
    have := n.le_nu
    omega
  · intro h
    obtain ⟨M,m,s⟩ := maximum (dropCol E v)
    have := nu_dropCol E v
    exact ⟨M,m.restoreCol,by omega,fun a ha => (m.edge _ ha).2⟩

/-- The neighbours of the newly added column that remain exposable are
exactly those jointly exposable with another hit before the addition. -/
theorem survives_iff_compatible {x : L} (e : E x v) :
    Exposed E x ↔ ∃ y, y ≠ x ∧ E y v ∧ Compatible (dropCol E v) x y := by
  classical
  constructor
  · intro h
    have hit : Hit E v := ⟨x,e,mem_D.mp (D_delete_cols E (· ≠ v) (mem_D.mpr h))⟩
    have inc := (hit_iff_increment _ _).mp hit
    obtain ⟨M,m,s,f⟩ := h
    obtain ⟨y,hy,N,n,z,g,sub⟩ := delete_col_edge (v := v) m s (by omega)
    exact ⟨y,f _ hy,m.edge _ hy,N,n,z,fun a ha => ⟨f a (sub ha),g a ha⟩⟩
  · rintro ⟨y,ne,ey,M,m,s,f⟩
    obtain ⟨n,z⟩ := add_col m (fun a ha => (f a ha).2) ey
    have := n.le_nu
    have := (nu_dropCol E v).2
    refine ⟨_,n,by omega,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ne
    · exact (f a ha).1

theorem nbr_D_iff_compatible (E : L → R → Prop) (v : R) :
    v ∈ nbr E (D E) ↔
      ∃ x y, x ≠ y ∧ E x v ∧ E y v ∧ Compatible (dropCol E v) x y := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := mem_nbr.mp h
    obtain ⟨y,ne,ey,c⟩ := (survives_iff_compatible e).mp (mem_D.mp hx)
    exact ⟨x,y,ne.symm,e,ey,c⟩
  · rintro ⟨x,y,ne,e,ey,c⟩
    exact mem_nbr.mpr ⟨x,mem_D.mpr ((survives_iff_compatible e).mpr ⟨y,ne.symm,ey,c⟩),e⟩

/-- A successful one-edge star makes every incompatible row nonexposable. -/
theorem single_hit {x y : L} (e : E x v) (only : ∀ i, E i v → i = x)
    (hit : Exposed (dropCol E v) x) (survives : Exposed E y) :
    Compatible (dropCol E v) x y := by
  have inc := (hit_iff_increment E v).mp ⟨x,e,hit⟩
  obtain ⟨M,m,s,f⟩ := survives
  obtain ⟨i,hi,N,n,z,g,sub⟩ := delete_col_edge (v := v) m s (by omega)
  have eq := only i (m.edge _ hi)
  subst i
  exact ⟨N,n,z,fun a ha => ⟨g a ha,f a (sub ha)⟩⟩

#print axioms hit_iff_increment
#print axioms col_free_iff_no_hit
#print axioms nbr_D_iff_compatible
#print axioms single_hit
end KS
