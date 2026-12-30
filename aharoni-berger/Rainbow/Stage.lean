module
public import Rainbow.Reserves

@[expose] public section
namespace Rainbow
open Classical Finset
variable {I X Y : Type} {E : Board I X Y} {R S B : Finset I}
  {P M : Finset X} {A : Set (Picks I X Y)} {D Z : Finset Y} {f : ℕ}

theorem trim_twice (E : Board I X Y) (D Z : Finset Y) :
    trim (trim E D) Z = trim E (D ∪ Z) := by
  funext i
  ext b
  simp [trim,and_assoc]

theorem project (hc : R.card = P.card + 1) (ha : Stable E R P A) (ne : A.Nonempty)
    (hb : Present B A) :
    ∃ S ⊆ R, ∃ M ⊆ P, ∃ Z : Finset Y, Z.card ≤ B.card ∧ M.card+B.card = P.card ∧
      S.card = M.card+1 ∧ Closed (trim E Z) S M := by
  induction B using Finset.induction_on generalizing E R P A with
  | empty =>
    have h : trim E ∅ = E := by funext i; simp [trim]
    exact ⟨R,Subset.rfl,P,Subset.rfl,∅,le_rfl,by simp,hc,by rw [h]; exact ⟨A,ne,ha⟩⟩
  | @insert i B hi ih =>
    obtain ⟨T,ht⟩ := ne
    obtain ⟨e,het,eq⟩ := mem_image.mp (hb T ht (mem_insert_self i B))
    subst i
    have ha' := reduce_stable ha hb (mem_insert_self e.1 B)
    have hb' := reduce_present (e := e) hb
    rw [erase_insert hi] at hb'
    have ne' : (Reduce e A).Nonempty :=
      ⟨T.erase e, notMem_erase _ _, by rw [insert_erase het]; exact ht⟩
    have hp : e.2.1 ∈ P := by
      rw [← (ha T ht).2.1]
      exact mem_image_of_mem _ het
    have hp' := card_erase_of_mem hp
    have hr' := card_erase_of_mem ((ha T ht).1.1 e het).1
    have pos := card_pos.mpr (show P.Nonempty from ⟨_,hp⟩)
    obtain ⟨S,ss,M,sm,Z,hz,hm,cs,cl⟩ := ih (by omega) ha' ne' hb'
    rw [trim_twice] at cl
    rw [card_insert_of_notMem hi]
    exact ⟨S,ss.trans (erase_subset _ _),M,sm.trans (erase_subset _ _),_,by
      apply (card_union_le _ _).trans
      rw [card_singleton]; omega,by omega,cs,cl⟩

def Stage (E : Board I X Y) (R : Finset I) (P : Finset X) (D : Finset Y) (f : ℕ) : Prop :=
  ∃ S ⊆ R, ∃ M ⊆ P, ∃ Z : Finset Y, Z.card ≤ f ∧ M.card+f = P.card ∧
    S.card = M.card+1 ∧ Closed (trim (trim E D) Z) S M

theorem initial_stage (hc : R.card = P.card+1) (cl : Closed E R P) : Stage E R P ∅ 0 := by
  have h : trim E ∅ = E := by funext i; simp [trim]
  exact ⟨R,Subset.rfl,P,Subset.rfl,∅,le_rfl,rfl,hc,by rw [h,h];exact cl⟩

theorem advance (ss : S ⊆ R) (sm : M ⊆ P) (hz : Z.card ≤ f) (hm : M.card+f = P.card)
    (cs : S.card = M.card+1) (ha : Stable (trim (trim E D) Z) S M A)
    (ne : A.Nonempty) (hb : Present B A) : Stage E R P D (f+B.card) := by
  obtain ⟨S',s',M',m',Z',z',hm',cs',cl⟩ := project cs ha ne hb
  rw [trim_twice (trim E D)] at cl
  exact ⟨S',s'.trans ss,M',m'.trans sm,_,(card_union_le _ _).trans (Nat.add_le_add hz z'),
    by omega,cs',cl⟩

theorem stage_step (ss : S ⊆ R) (sm : M ⊆ P) (hz : Z.card ≤ f) (hm : M.card+f = P.card)
    (cs : S.card = M.card+1) (cl : Closed (trim (trim E D) Z) S M)
    (maximal : ∀ g, Stage E R P D g → g ≤ f) (y : Y) :
    Stage E R P (insert y D) (f+(S.filter (Hit (trim (trim E D) Z) M {y})).card) := by
  obtain ⟨A,⟨T,ht⟩,ha⟩ := cl
  obtain ⟨W,sub,st,free⟩ := split_class ha ht
  have pres : Present (W.image Prod.fst) (anchored A W) :=
    fun _ hu => image_mono _ hu.2
  have bound := maximal _ (advance ss sm hz hm cs st ⟨T,ht,sub⟩ pres)
  rw [card_image_iff.mpr ((ha T ht).1.2.1.mono sub)] at bound
  have empty : W = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨U,hu,hy⟩ := free y (by rw [empty];simp)
  have stable := stable_trim (D:={y}) st
  have eq : trim (trim (trim E D) Z) {y} = trim (trim E (insert y D)) Z := by
    rw [trim_twice (trim E D),trim_twice,trim_twice]
    congr 1
    ext z
    simp
  rw [eq] at stable
  apply advance ss sm hz hm cs stable ⟨U,hu,hy⟩
  intro V hv i hi
  exact forced st hv.1 hv.2 (mem_filter.mp hi).1 (mem_filter.mp hi).2

theorem stage_le (h : Stage E R P D f) : f ≤ P.card := by
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := h
  omega

end Rainbow
