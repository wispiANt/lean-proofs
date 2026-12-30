module
public import Copies

@[expose] public noncomputable section
namespace Shore
open Set Sum
variable {X Y A B : Type*} {n : ℕ}
  [Fintype X] [Fintype Y] [DecidableEq X] [Finite A] [Finite B]
  (G : X → Y → Prop) [DecidableRel G] (T : SimpleGraph (A ⊕ B)) (v : Y → Vec n)

def Bound (S : Set (A ⊕ B)) (r : A ⊕ B) : Prop :=
  ∀ p, (cols S).ncard = p → p ≤ n →
    cost G v (fits G T S r p) ≤ (rows S).ncard * unitCost X Y

omit [Finite B] in
lemma count_row {S : Set (A ⊕ B)} {a : A} (h : inl a ∈ S) :
    (rows (S \ {inl a})).ncard + 1 = (rows S).ncard := by
  have e : rows (S \ {inl a}) = rows S \ {a} := by ext; simp [rows]
  rw [e]
  exact ncard_sdiff_singleton_add_one (show a ∈ rows S from h)

omit [Finite A] in
lemma count_col {S : Set (A ⊕ B)} {b : B} (h : inr b ∈ S) :
    1 + (cols (S \ {inr b})).ncard = (cols S).ncard := by
  have e : cols (S \ {inr b}) = cols S \ {b} := by ext; simp [cols]
  rw [e,Nat.add_comm]
  exact ncard_sdiff_singleton_add_one (show b ∈ cols S from h)

variable (hv : General v) (hy : n+1 ≤ Fintype.card Y)
include hv hy

lemma combine {L R : Set (A ⊕ B)} (r : A ⊕ B) (hd : Disjoint L R)
    (sep : ∀ u ∈ L, ∀ w ∈ R, ¬ T.Adj u w)
    (hl : Bound G T v L r) (hr : Bound G T v R r) : Bound G T v (L ∪ R) r := by
  have er : (rows (L ∪ R)).ncard = (rows L).ncard + (rows R).ncard :=
    ncard_union_eq (s := rows L) (t := rows R)
      (Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha hb)
  have ec : (cols (L ∪ R)).ncard = (cols L).ncard + (cols R).ncard :=
    ncard_union_eq (s := cols L) (t := cols R)
      (Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hd ha hb)
  intro p ep hn
  rw [ec] at ep
  subst p
  rw [er,Nat.cast_add,add_mul]
  refine le_trans (cost_split G v hv hy (fits G T L r (cols L).ncard)
    (fits G T R r (cols R).ncard) _ (fits_mono _ _ _ _) (fits_mono _ _ _ _)
    (fits_mono _ _ _ _) hn (fun x y U V h a b ha hb _ =>
      fits_glue G T hd sep r x y U V h a b ha hb)) ?_
  exact add_le_add (hl _ rfl (by omega)) (hr _ rfl (by omega))

variable [Nonempty X] [Nonempty Y]

omit hy [Nonempty X] [Finite A] in
lemma new_row (hd : ∀ x, n+1 ≤ degree G x)
    {S : Set (A ⊕ B)} {a : A} {b : B} (hb : inr b ∈ S)
    (one : ∀ c, inr c ∈ S → T.Adj (inl a) (inr c) → c = b)
    (ih : Bound G T v (S \ {inr b}) (inr b)) : Bound G T v S (inl a) := by
  intro p ep hn
  have e := (count_col hb).trans ep
  clear ep
  subst p
  obtain ⟨z⟩ := (inferInstance : Nonempty Y)
  refine le_trans (cost_row G v hv hd (fun x => fits G T S (inl a) _ x z)
    (fits G T (S \ {inr b}) (inr b) _) hn
    (fun x y U hx hxy => attach_row G T hb one x y z U hx hxy)) ?_
  have h := ih _ rfl (by omega)
  rwa [rows_erase] at h

omit [Nonempty Y] [Finite B] in
lemma new_column {S : Set (A ⊕ B)} {a : A} {b : B} (ha : inl a ∈ S)
    (one : ∀ u, inl u ∈ S → T.Adj (inr b) (inl u) → u = a)
    (ih : Bound G T v (S \ {inl a}) (inl a)) : Bound G T v S (inr b) := by
  intro p ep hn
  obtain ⟨w⟩ := (inferInstance : Nonempty X)
  refine le_trans (cost_column G v hv hy (fits G T S (inr b) p w)
    (fits G T (S \ {inl a}) (inl a) p) hn (fits_mono _ _ _ _ _)
    (fun x y U _ hxy => attach_col G T ha one x w y U hxy)) ?_
  rw [← count_row ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add (ih p (by rw [cols_erase]; exact ep) hn) le_rfl

theorem tree_cost (hd : ∀ x, n+1 ≤ degree G x) (ht : T.IsAcyclic) (hc : Crossing T)
    {D : Set (A ⊕ B)} {r : A ⊕ B} (h : Joined T D r) :
    Bound G T v (D \ {r}) r := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  refine branch_induction ht D (fun S u => Bound G T v (S \ {u}) u)
    ?_ ?_ D r (Subset.rfl) h
  · intro u _
    rw [sdiff_self]
    intro p ep _
    have hp : p = 0 := by simpa [cols] using ep.symm
    rw [hp]
    rw [cost_base G v hv hy _ ?_]
    · simp [rows]
    intro x y U a
    refine ⟨fun _ => x,fun _ => y,?_,?_,?_,?_,?_⟩ <;> simp [rows,cols]
  · intro L R u c _ hu hc' d adj cross ihl ihr
    have hn : u ∉ R := fun hv => Set.disjoint_left.mp d hu hv
    have eq : (L ∪ R) \ {u} = L \ {u} ∪ R := by
      ext z
      simp only [mem_sdiff,mem_union,mem_singleton_iff]
      by_cases he : z = u
      · subst z; simp [hn]
      · simp [he]
    rw [eq]
    refine combine G T v hv hy u (d.mono_left sdiff_subset)
      (fun w hw z hz e => hw.2 (cross _ hw.1 _ hz e).1) ihl ?_
    cases u with
    | inl a =>
      cases c with
      | inl a' => exact (hc.1 _ _ adj).elim
      | inr b =>
        exact new_row G T v hv hd hc' (fun _ hw e => inr.inj (cross _ hu _ hw e).2) ihr
    | inr b =>
      cases c with
      | inr b' => exact (hc.2 _ _ adj).elim
      | inl a =>
        exact new_column G T v hv hy hc' (fun _ hw e => inl.inj (cross _ hu _ hw e).2) ihr

end Shore
