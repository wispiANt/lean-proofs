module
public import Cost
public import Strip

@[expose] public noncomputable section
namespace Shore
open Set Sum
variable {X Y A B : Type*} {p q : ℕ}
  (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B))

def rows (S : Set (A ⊕ B)) := {a | inl a ∈ S}
def cols (S : Set (A ⊕ B)) := {b | inr b ∈ S}

def rowOK (r : A ⊕ B) (x : X) (y : Y) (a : A) (z : X) :=
  match r with
  | inl _ => z ≠ x
  | inr b => T.Adj (inl a) (inr b) → G z y

def colOK (r : A ⊕ B) (x : X) (b : B) (z : Y) :=
  match r with
  | inl a => T.Adj (inl a) (inr b) → G x z
  | inr _ => True

/-- S omits the root r. Only nonroot column images are enumerated.
Injectivity of column labels will follow from the nonzero wedge. -/
def fits (S : Set (A ⊕ B)) (r : A ⊕ B) (p : ℕ) : Test X Y p :=
  fun x y U t => ∃ (f : A → X) (g : B → Y),
    InjOn f (rows S) ∧
    (∀ a, inl a ∈ S → f a ∈ U ∧ rowOK G T r x y a (f a)) ∧
    (∀ b, inr b ∈ S → colOK G T r x b (g b)) ∧
    (∀ a, inl a ∈ S → ∀ b, inr b ∈ S → T.Adj (inl a) (inr b) → G (f a) (g b)) ∧
    g '' cols S = range t

lemma fits_mono (S : Set (A ⊕ B)) (r : A ⊕ B) (x : X) (y : Y) :
    Monotone (fits G T S r p x y) := by
  rintro U V h t ⟨f,g,hf,hu,hg,he,ht⟩
  exact ⟨f,g,hf,fun a ha => ⟨h (hu a ha).1,(hu a ha).2⟩,hg,he,ht⟩

lemma range_append (a : Fin p → Y) (b : Fin q → Y) :
    range (Fin.append a b) = range a ∪ range b := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact .inl ⟨i,(Fin.append_left _ _ _).symm⟩
    | right i => exact .inr ⟨i,(Fin.append_right _ _ _).symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,Fin.append_left _ _ i⟩
    · exact ⟨_,Fin.append_right _ _ i⟩

lemma fits_glue {L R : Set (A ⊕ B)} (hd : Disjoint L R)
    (sep : ∀ u ∈ L, ∀ w ∈ R, ¬ T.Adj u w)
    (r : A ⊕ B) (x : X) (y : Y) (U V : Set X) (h : Disjoint U V)
    (a : Fin p → Y) (b : Fin q → Y) (ha : fits G T L r p x y U a)
    (hb : fits G T R r q x y V b) :
    fits G T (L ∪ R) r (p+q) x y (U ∪ V) (Fin.append a b) := by
  classical
  obtain ⟨f,g,hf,fu,gu,eu,tu⟩ := ha
  obtain ⟨j,k,hj,jv,kv,ev,tv⟩ := hb
  let F := fun u => if inl u ∈ L then f u else j u
  let H := fun w => if inr w ∈ L then g w else k w
  have fl (u) (hu : inl u ∈ L) : F u = f u := ite_eq_left hu
  have fr (u) (hu : inl u ∈ R) : F u = j u :=
    ite_eq_right (fun hh => Set.disjoint_left.mp hd hh hu)
  have gl (w) (hw : inr w ∈ L) : H w = g w := ite_eq_left hw
  have gr (w) (hw : inr w ∈ R) : H w = k w :=
    ite_eq_right (fun hh => Set.disjoint_left.mp hd hh hw)
  have diff (u w) (hu : inl u ∈ L) (hw : inl w ∈ R) : F u ≠ F w := by
    rw [fl _ hu,fr _ hw]
    exact fun eq => Set.disjoint_left.mp h (fu u hu).1 (eq.symm ▸ (jv w hw).1)
  refine ⟨F,H,?_,?_,?_,?_,?_⟩
  · rintro u (hu|hu) w (hw|hw) eq
    · rw [fl _ hu,fl _ hw] at eq
      exact hf hu hw eq
    · exact (diff _ _ hu hw eq).elim
    · exact (diff _ _ hw hu eq.symm).elim
    · rw [fr _ hu,fr _ hw] at eq
      exact hj hu hw eq
  · rintro u (hu|hu)
    · rw [fl _ hu]
      exact ⟨Or.inl (fu u hu).1,(fu u hu).2⟩
    · rw [fr _ hu]
      exact ⟨Or.inr (jv u hu).1,(jv u hu).2⟩
  · rintro w (hw|hw)
    · rw [gl _ hw]; exact gu w hw
    · rw [gr _ hw]; exact kv w hw
  · rintro u (hu|hu) w (hw|hw) e
    · rw [fl _ hu,gl _ hw]; exact eu u hu w hw e
    · exact (sep _ hu _ hw e).elim
    · exact (sep _ hw _ hu e.symm).elim
    · rw [fr _ hu,gr _ hw]; exact ev u hu w hw e
  · rw [range_append,← tu,← tv,show cols (L ∪ R) = cols L ∪ cols R from rfl,image_union]
    exact congrArg₂ (· ∪ ·) (show EqOn H g (cols L) from gl).image_eq
      (show EqOn H k (cols R) from gr).image_eq

lemma rows_erase (S : Set (A ⊕ B)) (b : B) : rows (S \ {inr b}) = rows S := by
  ext a; simp [rows]

lemma cols_erase (S : Set (A ⊕ B)) (a : A) : cols (S \ {inl a}) = cols S := by
  ext b; simp [cols]

lemma col_insert {S : Set (A ⊕ B)} {b : B} (hb : inr b ∈ S)
    (g : B → Y) (y : Y) [DecidableEq B] :
    Function.update g b y '' cols S = {y} ∪ g '' cols (S \ {inr b}) := by
  ext z
  constructor
  · rintro ⟨c,hc,rfl⟩
    by_cases e : c = b
    · subst c; exact Or.inl (Function.update_self _ _ _)
    · exact Or.inr ⟨c,⟨hc,fun h => e (inr.inj h)⟩,(Function.update_of_ne e _ _).symm⟩
  · rintro (h|⟨c,hc,rfl⟩)
    · exact ⟨b,hb,(Function.update_self _ _ _).trans (Eq.symm h)⟩
    · exact ⟨c,hc.1,Function.update_of_ne (fun e : c = b => hc.2 (congrArg inr e)) _ _⟩

lemma attach_row {S : Set (A ⊕ B)} {a : A} {b : B} (hb : inr b ∈ S)
    (one : ∀ c, inr c ∈ S → T.Adj (inl a) (inr c) → c = b)
    (x : X) (y z : Y) (U : Set X) (hx : x ∉ U) (hxy : G x y) (t : Fin p → Y)
    (h : fits G T (S \ {inr b}) (inr b) p x y U t) :
    fits G T S (inl a) (1+p) x z U (Fin.append (fun _ : Fin 1 => y) t) := by
  classical
  obtain ⟨f,g,hf,hu,_,he,ht⟩ := h
  rw [rows_erase] at hf
  refine ⟨f,Function.update g b y,hf,?_,?_,?_,?_⟩
  · intro u h
    have hf' := (hu u ⟨h,by simp⟩).1
    exact ⟨hf',fun e : f u = x => hx (e ▸ hf')⟩
  · intro c hc
    change T.Adj (inl a) (inr c) → _
    intro e
    rw [one c hc e,Function.update_self]
    exact hxy
  · intro u h c hc e
    by_cases eq : c = b
    · subst c; rw [Function.update_self]; exact (hu u ⟨h,by simp⟩).2 e
    rw [Function.update_of_ne eq]
    exact he u ⟨h,by simp⟩ c ⟨hc,fun e => eq (inr.inj e)⟩ e
  · rw [col_insert hb,range_append,ht,Set.range_const]

lemma attach_col {S : Set (A ⊕ B)} {a : A} {b : B} (_ha : inl a ∈ S)
    (one : ∀ u, inl u ∈ S → T.Adj (inr b) (inl u) → u = a)
    (x w : X) (y : Y) (U : Set X) (hxy : G x y) (t : Fin p → Y)
    (h : fits G T (S \ {inl a}) (inl a) p x y U t) :
    fits G T S (inr b) p w y (insert x U) t := by
  classical
  obtain ⟨f,g,hf,hu,hg,he,ht⟩ := h
  rw [cols_erase] at ht
  let F := Function.update f a x
  have fa : F a = x := Function.update_self _ _ _
  have old (u) (h : u ≠ a) : F u = f u := Function.update_of_ne h _ _
  have mem (u) (h : inl u ∈ S) (e : u ≠ a) : inl u ∈ S \ {inl a} :=
    ⟨h,fun eq => e (inl.inj eq)⟩
  refine ⟨F,g,?_,?_,fun _ _ => trivial,?_,ht⟩
  · intro u h v k eq
    by_cases eu : u = a
    · subst u
      by_contra en
      exact (hu v (mem v k (Ne.symm en))).2 ((old v (Ne.symm en)).symm.trans (eq.symm.trans fa))
    by_cases ev : v = a
    · subst v
      exact ((hu u (mem u h eu)).2 ((old u eu).symm.trans (eq.trans fa))).elim
    rw [old _ eu,old _ ev] at eq
    exact hf (mem u h eu) (mem v k ev) eq
  · intro u h
    constructor
    · by_cases e : u = a
      · subst u; exact Or.inl fa
      rw [old _ e]
      exact Or.inr (hu u (mem u h e)).1
    · change T.Adj (inl u) (inr b) → _
      intro e
      rw [one u h e.symm,fa]
      exact hxy
  · intro u h c hc e
    by_cases eu : u = a
    · subst u; rw [fa]; exact hg c ⟨hc,by simp⟩ e
    rw [old _ eu]
    exact he u (mem u h eu) c ⟨hc,by simp⟩ e

end Shore
