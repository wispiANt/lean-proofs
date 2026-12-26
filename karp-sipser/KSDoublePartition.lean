module

public import KSDouble

@[expose] public section

/-!
# A decomposition of a symmetric double cover

The vertices outside the exposable set and its neighbourhood satisfy
Hall's condition internally. Repeatedly removing ordinary leaf pairs there
leaves a part of minimum degree two. Reinsert each pair in reverse order.
If its centre touches the current stable set, add its leaf to the stable set.
-/
namespace KSDouble
open Finset KS
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {E : V → V → Prop}

def Two (E : V → V → Prop) (S : Finset V) (x : V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ E x u ∧ E x v

omit [DecidableEq V] in
theorem two_D (sym : ∀ i j, E i j → E j i) (v : V) (hv : v ∈ nbr E (D E)) :
    Two E (D E) v := by
  obtain ⟨x,hx,e⟩ := mem_nbr.mp hv
  obtain ⟨y,ne,ey,M,hm,eq,fr⟩ := (survives_iff_compatible e).mp (mem_D.mp hx)
  have c : Compatible (dropCol E v) y x := ⟨M,hm,eq,fun a ha => (fr a ha).symm⟩
  have hy := (survives_iff_compatible ey).mpr ⟨x,ne.symm,e,c⟩
  exact ⟨x,hx,y,mem_D.mpr hy,ne.symm,sym _ _ e,sym _ _ ey⟩

def residual (E : V → V → Prop) : Finset V := (univ \ D E) \ nbr E (D E)

@[simp] theorem mem_residual {v : V} : v ∈ residual E ↔ v ∉ D E ∧ v ∉ nbr E (D E) := by
  simp [residual]

def HallOn (E : V → V → Prop) (R : Finset V) :=
  ∀ S ⊆ R, S.card ≤ (nbr E S ∩ R).card

theorem residual_hall (sym : ∀ i j, E i j → E j i) : HallOn E (residual E) := by
  intro S hS
  have dis : Disjoint (D E) S := disjoint_left.mpr fun _ hi hs => (mem_residual.mp (hS hs)).1 hi
  have sub : nbr E (D E ∪ S) ⊆ nbr E (D E) ∪ (nbr E S ∩ residual E) := by
    intro v hv
    obtain ⟨x,hx,e⟩ := mem_nbr.mp hv
    by_cases h : v ∈ nbr E (D E)
    · exact mem_union_left _ h
    rcases mem_union.mp hx with a | a
    · exact False.elim (h (mem_nbr.mpr ⟨x,a,e⟩))
    refine mem_union_right _ (mem_inter.mpr ⟨mem_nbr.mpr ⟨x,a,e⟩,mem_residual.mpr ⟨?_,h⟩⟩)
    exact fun hd => (mem_residual.mp (hS a)).2 (mem_nbr.mpr ⟨v,hd,sym _ _ e⟩)
  have u := (card_le_card sub).trans (card_union_le _ _)
  have h := hallBound E (D E ∪ S)
  rw [card_union_of_disjoint dis] at h
  have d := deficit E
  omega

variable {R S : Finset V} {a b : V}

theorem HallOn.peel (h : HallOn E R) (ha : a ∈ R)
    (symmE : ∀ i j, E i j → E j i) (l : ∀ j ∈ R, E a j → j = b) :
    HallOn E ((R.erase a).erase b) := by
  intro S hS
  have sub : S ⊆ R := hS.trans ((erase_subset _ _).trans (erase_subset _ _))
  have na : a ∉ S := fun hs => (mem_erase.mp (mem_of_mem_erase (hS hs))).1 rfl
  have nb : b ∉ S := fun hs => (mem_erase.mp (hS hs)).1 rfl
  have left := h (insert a S) (insert_subset ha sub)
  rw [card_insert_of_notMem na] at left
  have inc : nbr E (insert a S) ∩ R ⊆ insert b (nbr E S ∩ (R.erase a).erase b) := by
    intro y hy
    obtain ⟨hny,yr⟩ := mem_inter.mp hy
    obtain ⟨x,hx,ex⟩ := mem_nbr.mp hny
    rcases mem_insert.mp hx with rfl | hs
    · exact mem_insert.mpr (.inl (l _ yr ex))
    by_cases eq : y = b
    · exact mem_insert.mpr (.inl eq)
    have ny : y ≠ a := by
      intro eqy
      subst a
      exact nb ((l x (sub hs) (symmE x y ex)) ▸ hs)
    exact mem_insert_of_mem (mem_inter.mpr ⟨mem_nbr.mpr ⟨x,hs,ex⟩,
      mem_erase.mpr ⟨eq,mem_erase.mpr ⟨ny,yr⟩⟩⟩)
  exact Nat.le_of_succ_le_succ (left.trans ((card_le_card inc).trans (card_insert_le _ _)))

/-- A directed representation of an ordinary perfect matching. -/
def Pairs (E : V → V → Prop) (P : Finset V) : Prop :=
  ∃ σ : Equiv.Perm ↥P, Function.Involutive σ ∧ ∀ x : ↥P, E x (σ x)

def Across (E : V → V → Prop) (L M : Finset V) : Prop :=
  ∃ σ : ↥L ≃ ↥M, ∀ x : ↥L, E x (σ x)

structure Split (E : V → V → Prop) (R L M C P : Finset V) : Prop where
  cover : R = L ∪ M ∪ C ∪ P
  lm : Disjoint L M
  lc : Disjoint L C
  lp : Disjoint L P
  mc : Disjoint M C
  mp : Disjoint M P
  cp : Disjoint C P
  left : ∀ i ∈ L, ∀ j ∈ R, E i j → j ∈ M
  rest : ∀ i ∈ P, ∀ j ∈ L ∪ C, ¬ E i j
  manyM : ∀ i ∈ M, Two E (L ∪ C) i
  manyC : ∀ i ∈ C, Two E C i
  across : Across E L M
  pairs : Pairs E P

structure Partition (E : V → V → Prop) (X N L M C P : Finset V) : Prop where
  expo : X = D E
  touch : N = nbr E X
  xn : Disjoint X N
  manyN : ∀ i ∈ N, Two E X i
  split : Split E ((univ \ X) \ N) L M C P
  stable : KSWarning.Stable E (fun i => i ∈ X ∪ L ∪ C)

variable {L M C P : Finset V}

omit [Fintype V] in
theorem Across.add (h : Across E L M) (na : a ∉ L) (nb : b ∉ M) (e : E a b) :
    Across E (insert a L) (insert b M) := by
  obtain ⟨σ,hσ⟩ := h
  let f (x : ↥(insert a L)) : ↥(insert b M) :=
    if eq : x.val = a then ⟨b,mem_insert_self _ _⟩ else
      ⟨σ ⟨x.val,mem_of_mem_insert_of_ne x.property eq⟩,mem_insert_of_mem (Subtype.property _)⟩
  have hinj : Function.Injective f := by
    intro x y heq
    have v := congrArg Subtype.val heq
    unfold f at v
    split at v <;> split at v
    · exact Subtype.ext (by grind)
    · simp only at v; exact False.elim (nb (v.symm ▸ Subtype.property _ : b ∈ M))
    · simp only at v; exact False.elim (nb (v ▸ Subtype.property _ : b ∈ M))
    · exact Subtype.ext (congrArg (fun t : ↥L => t.val) (σ.injective (Subtype.ext v)))
  have hcard : Fintype.card ↥(insert a L) = Fintype.card ↥(insert b M) := by
    simpa [na,nb] using Fintype.card_congr σ
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hcard⟩),?_⟩
  intro x
  change E x (f x)
  unfold f
  split
  · simp [*]
  · rename_i ne; exact hσ ⟨_,mem_of_mem_insert_of_ne x.property ne⟩

omit [Fintype V] in
theorem Pairs.add (h : Pairs E P) (na : a ∉ P) (nb : b ∉ P) (ne : a ≠ b)
    (e : E a b) (e' : E b a) : Pairs E (insert a (insert b P)) := by
  obtain ⟨σ,hs,hσ⟩ := h
  let T := insert a (insert b P)
  let f (x : ↥T) : ↥T :=
    if i : x.val = a then ⟨b,by simp [T]⟩ else
    if j : x.val = b then ⟨a,by simp [T]⟩ else
      ⟨σ ⟨x.val,mem_of_mem_insert_of_ne (mem_of_mem_insert_of_ne x.property i) j⟩,
        mem_insert_of_mem (mem_insert_of_mem (Subtype.property _))⟩
  have fa (x : ↥T) (hx : x.val = a) : (f x).val = b := by simp [f,hx]
  have fb (x : ↥T) (hx : x.val = b) : (f x).val = a := by simp [f,hx,ne.symm]
  have fp (x : ↥T) (hx : x.val ∈ P) : (f x).val = σ ⟨x.val,hx⟩ := by
    have i : x.val ≠ a := fun eq => na (eq ▸ hx)
    have j : x.val ≠ b := fun eq => nb (eq ▸ hx)
    simp [f,i,j]
  have hi : Function.Involutive f := by
    intro x
    apply Subtype.ext
    rcases mem_insert.mp x.property with i | i
    · exact (fb _ (fa _ i)).trans i.symm
    rcases mem_insert.mp i with j | j
    · exact (fa _ (fb _ j)).trans j.symm
    have mem : (f x).val ∈ P := by rw [fp _ j]; exact Subtype.property _
    rw [fp _ mem]
    have eq : (⟨(f x).val,mem⟩ : ↥P) = σ ⟨x.val,j⟩ := Subtype.ext (fp _ j)
    rw [eq,hs]
  refine ⟨Equiv.ofBijective f hi.bijective,hi,?_⟩
  intro x
  change E x (f x)
  rcases mem_insert.mp x.property with i | i
  · rwa [fa _ i,i]
  rcases mem_insert.mp i with j | j
  · rwa [fb _ j,j]
  rw [fp _ j]
  exact hσ ⟨_,j⟩

omit [Fintype V] in
private theorem Split.extend (sym : ∀ i j, E i j → E j i)
    (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b)
    (e : E a b) (l : ∀ j ∈ R, E a j → j = b)
    (s : Split E ((R.erase a).erase b) L M C P) :
    ∃ L' M' C' P', Split E R L' M' C' P' := by
  have cov (i : V) : i ≠ b ∧ i ≠ a ∧ i ∈ R ↔ ((i ∈ L ∨ i ∈ M) ∨ i ∈ C) ∨ i ∈ P := by
    simpa only [mem_erase,mem_union] using Finset.ext_iff.mp s.cover i
  have xa := cov a
  have xb := cov b
  simp only [ne_self_iff_false, false_and, and_false, false_iff, not_or] at xa xb
  obtain ⟨⟨⟨al,am⟩,ac⟩,ap⟩ := xa
  obtain ⟨⟨⟨bl,bm⟩,bc⟩,bp⟩ := xb
  have noA (i : V) (hi : i ∈ L ∪ C ∪ P) : ¬ E i a := by
    intro ei
    have r := (cov i).mpr (by simp only [mem_union] at hi; tauto)
    exact r.1 (l i r.2.2 (sym _ _ ei))
  by_cases touch : ∃ x ∈ L ∪ C, E b x
  · refine ⟨insert a L,insert b M,C,P,?_,?_,?_,?_,?_,?_,s.cp,?_,?_,?_,s.manyC,
      s.across.add al bm e,s.pairs⟩
    · ext i
      have := cov i
      simp only [mem_union,mem_insert]
      grind
    · simp [disjoint_insert_left,disjoint_insert_right,ne.symm,am,bl,s.lm]
    · simp [disjoint_insert_left,ac,s.lc]
    · simp [disjoint_insert_left,ap,s.lp]
    · simp [disjoint_insert_left,bc,s.mc]
    · simp [disjoint_insert_left,bp,s.mp]
    · intro i hi j hj h
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_insert.mpr (.inl (l _ hj h))
      by_cases eq : j = b
      · exact mem_insert.mpr (.inl eq)
      have ja : j ≠ a := fun hj' => noA i (by simp [hi]) (hj' ▸ h)
      exact mem_insert_of_mem (s.left i hi j (by simp [eq,ja,hj]) h)
    · intro i hi j hj h
      rcases mem_union.mp hj with hj | hj
      · rcases mem_insert.mp hj with rfl | hj
        · exact noA i (by simp [hi]) h
        exact s.rest _ hi _ (mem_union_left _ hj) h
      exact s.rest _ hi _ (mem_union_right _ hj) h
    · have sub : L ∪ C ⊆ insert a L ∪ C := union_subset_union (subset_insert _ _) Subset.rfl
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · obtain ⟨x,hx,ex⟩ := touch
        exact ⟨a,by simp,x,sub hx,fun eq => (show a ∉ L ∪ C by simp [al,ac]) (eq.symm ▸ hx),
          sym _ _ e,ex⟩
      obtain ⟨x,hx,y,hy,t⟩ := s.manyM i hi
      exact ⟨x,sub hx,y,sub hy,t⟩
  refine ⟨L,M,C,insert a (insert b P),?_,s.lm,s.lc,?_,s.mc,?_,?_,?_,?_,s.manyM,s.manyC,
    s.across,s.pairs.add ap bp ne e (sym _ _ e)⟩
  · ext i
    have := cov i
    simp only [mem_union,mem_insert]
    grind
  · simp [disjoint_insert_right,al,bl,s.lp]
  · simp [disjoint_insert_right,am,bm,s.mp]
  · simp [disjoint_insert_right,ac,bc,s.cp]
  · intro i hi j hj h
    have ja : j ≠ a := fun hj' => noA i (by simp [hi]) (hj' ▸ h)
    have jb : j ≠ b := fun hj' => touch ⟨i,by simp [hi],sym _ _ (hj' ▸ h)⟩
    exact s.left i hi j (by simp [ja,jb,hj]) h
  · intro i hi j hj h
    rcases mem_insert.mp hi with rfl | hi
    · exact noA j (mem_union_left _ hj) (sym _ _ h)
    rcases mem_insert.mp hi with rfl | hi
    · exact touch ⟨j,hj,h⟩
    exact s.rest i hi j hj h

theorem split_exists (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i)
    {R : Finset V} (hall : HallOn E R) : ∃ L M C P, Split E R L M C P := by
  by_cases good : ∀ i ∈ R, Two E R i
  · have empty : ∀ x : ↥(∅ : Finset V), E x x := fun x => False.elim (notMem_empty _ x.property)
    refine ⟨∅,∅,R,∅,by simp,by simp,by simp,by simp,by simp,by simp,by simp,
      by simp,by simp,by simp,good,⟨Equiv.refl _,empty⟩,⟨Equiv.refl _,fun _ => rfl,empty⟩⟩
  push Not at good
  obtain ⟨a,ha,bad⟩ := good
  have h := hall {a} (singleton_subset_iff.mpr ha)
  rw [card_singleton] at h
  obtain ⟨b,hb⟩ := card_pos.mp h
  obtain ⟨e,hb⟩ := mem_inter.mp hb
  have edge : E a b := by simpa using e
  have ne : a ≠ b := fun eq => irr _ (eq ▸ edge)
  have l : ∀ j ∈ R, E a j → j = b :=
    fun j hj ej => Classical.byContradiction fun neq => bad ⟨j,hj,b,hb,neq,ej,edge⟩
  have lt : ((R.erase a).erase b).card < R.card :=
    (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem ha)
  obtain ⟨L,M,C,P,s⟩ := split_exists sym irr (hall.peel ha sym l)
  exact s.extend sym ha hb ne edge l
termination_by R.card

omit [DecidableEq V] [Fintype V] in
private theorem Two.other {x : V} (h : Two E S x) (v : V) : ∃ y ∈ S, y ≠ v ∧ E x y := by
  obtain ⟨i,hi,j,hj,ne,ei,ej⟩ := h
  by_cases e : i = v
  · exact ⟨j,hj,ne.symm.trans_eq e,ej⟩
  exact ⟨i,hi,e,ei⟩

private theorem stable_split (sym : ∀ i j, E i j → E j i)
    (s : Split E (residual E) L M C P) :
    KSWarning.Stable E (fun i => i ∈ D E ∪ L ∪ C) := by
  intro u v e hv
  change v ∈ D E ∪ L ∪ C at hv
  by_cases hn : u ∈ nbr E (D E)
  · obtain ⟨w,hw,nw,ew⟩ := (two_D sym u hn).other v
    exact ⟨w,nw,ew,by simp [hw]⟩
  have vl : v ∈ L ∪ C := by
    have nv : v ∉ D E := fun d => hn (mem_nbr.mpr ⟨v,d,sym _ _ e⟩)
    simpa [nv] using hv
  have vr : v ∈ residual E := by
    rw [s.cover]
    simp only [mem_union] at vl ⊢
    tauto
  have ur : u ∈ residual E := mem_residual.mpr
    ⟨fun d => (mem_residual.mp vr).2 (mem_nbr.mpr ⟨u,d,e⟩),hn⟩
  rw [s.cover] at ur
  simp only [mem_union] at ur
  rcases ur with ((hl | hm) | hc) | hp
  · have vm := s.left _ hl _ vr e
    rcases mem_union.mp vl with h | h
    · exact False.elim (disjoint_left.mp s.lm h vm)
    exact False.elim (disjoint_left.mp s.mc vm h)
  · obtain ⟨w,hw,nw,ew⟩ := (s.manyM _ hm).other v
    exact ⟨w,nw,ew,by simp only [mem_union] at hw ⊢; tauto⟩
  · obtain ⟨w,hw,nw,ew⟩ := (s.manyC _ hc).other v
    exact ⟨w,nw,ew,by simp [hw]⟩
  exact False.elim (s.rest _ hp _ vl e)

theorem partition_exists (sym : ∀ i j, E i j → E j i) (irr : ∀ i, ¬ E i i) :
    ∃ L M C P, Partition E (D E) (nbr E (D E)) L M C P := by
  obtain ⟨L,M,C,P,s⟩ := split_exists sym irr (residual_hall sym)
  exact ⟨L,M,C,P,rfl,rfl,independent_D sym,two_D sym,s,stable_split sym s⟩

end
end KSDouble
