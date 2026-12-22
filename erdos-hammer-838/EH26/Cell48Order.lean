module

public import EH26.MinimalDecode

/-! (R3). Extend a finite partial isomorphism of the painted
index order by back-and-forth. In particular the entire finite set
of supports, together with any guard positions, can be moved at once. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cell48
open Std Lean.Grind Trajectory Gap45
open scoped Classical
variable {C : Type} {c : Index → C}

structure Auto (c : Index → C) where
  toFun : Index → Index
  inv : Index → Index
  left : ∀ i, inv (toFun i) = i
  right : ∀ i, toFun (inv i) = i
  order : ∀ i j, toFun i < toFun j ↔ i < j
  paint : ∀ i, c (toFun i) = c i

namespace Back
abbrev Pairs := List (Index × Index)

structure Matches (c : Index → C) (l : Pairs) : Prop where
  paint : ∀ i j, (i,j) ∈ l → c j = c i
  order : ∀ i j, (i,j) ∈ l → ∀ x y, (x,y) ∈ l → (j < y ↔ i < x)

structure Rich (c : Index → C) (R : Index → Prop) : Prop where
  below : ∀ x, R x → ∀ a, ∃ y, R y ∧ y < x ∧ c y = a
  above : ∀ x, R x → ∀ a, ∃ y, R y ∧ x < y ∧ c y = a
  between : ∀ x y, R x → R y → x < y → ∀ a, ∃ z, R z ∧ x < z ∧ z < y ∧ c z = a
  any : ∀ a, ∃ x, R x ∧ c x = a

theorem total (h : Index.painted c) : Rich c (fun _ => True) where
  below x _ a := by
    obtain ⟨u,_,l,_,k,_⟩ := h.2 x a
    exact ⟨u,trivial,l,k⟩
  above x _ a := by
    obtain ⟨_,v,_,l,_,k⟩ := h.2 x a
    exact ⟨v,trivial,l,k⟩
  between x y _ _ l a := by
    obtain ⟨z,k⟩ := h.1 x y l a
    exact ⟨z,trivial,k⟩
  any a := by
    obtain ⟨u,_,_,_,k,_⟩ := h.2 ⟨[]⟩ a
    exact ⟨u,trivial,k⟩

theorem localRich (h : Index.painted c) (J : Window) : Rich c J.In where
  below x hx a := by
    obtain ⟨u,l,r,k⟩ := h.1 _ _ hx.1 a
    exact ⟨u,⟨l,Preorder.lt_trans r hx.2⟩,r,k⟩
  above x hx a := by
    obtain ⟨u,l,r,k⟩ := h.1 _ _ hx.2 a
    exact ⟨u,⟨Preorder.lt_trans hx.1 l,r⟩,l,k⟩
  between x y hx hy l a := by
    obtain ⟨z,u,v,k⟩ := h.1 x y l a
    exact ⟨z,⟨Preorder.lt_trans hx.1 u,Preorder.lt_trans v hy.2⟩,u,v,k⟩
  any a := by
    obtain ⟨u,l,r,k⟩ := h.1 _ _ J.lt a
    exact ⟨u,⟨l,r⟩,k⟩

theorem bound (r : Index → Index → Prop) (tot : ∀ a b, r a b ∨ r b a)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (l : Pairs) (P : Index → Prop) :
    (∀ i j, (i,j) ∈ l → ¬P i) ∨
    ∃ i j, (i,j) ∈ l ∧ P i ∧ ∀ x y, (x,y) ∈ l → P x → r y j := by
  induction l with
  | nil => exact .inl (by simp)
  | cons a l ih =>
    obtain ⟨u,v⟩ := a
    have refl := (tot v v).elim id id
    rcases ih with none|⟨i,j,m,p,t⟩
    · by_cases h : P u
      · refine .inr ⟨u,v,.head _,h,?_⟩
        intro x y n q
        rcases List.mem_cons.mp n with e|k
        · cases e; exact refl
        exact False.elim (none x y k q)
      exact .inl (by simp only [List.mem_cons,Prod.mk.injEq]; grind)
    by_cases h : P u ∧ r j v
    · refine .inr ⟨u,v,.head _,h.1,?_⟩
      intro x y n q
      rcases List.mem_cons.mp n with e|k
      · cases e; exact refl
      exact trans _ _ _ (t x y k q) h.2
    refine .inr ⟨i,j,.tail _ m,p,?_⟩
    intro x y n q
    rcases List.mem_cons.mp n with e|k
    · cases e
      exact (tot v j).resolve_right fun w => h ⟨q,w⟩
    exact t x y k q

variable {R : Index → Prop} {l : Pairs}

theorem place (rich : Rich c R) (ok : Matches c l) (inR : ∀ i j, (i,j) ∈ l → R j)
    (x : Index) :
    ∃ y, R y ∧ Matches c ((x,y)::l) := by
  by_cases known : ∃ y, (x,y) ∈ l
  · obtain ⟨y,m⟩ := known
    have sub : (x,y)::l ⊆ l := List.cons_subset.mpr ⟨m,fun _ k => k⟩
    exact ⟨y,inR _ _ m,fun i j n => ok.paint i j (sub n),
      fun i j n u v k => ok.order i j (sub n) u v (sub k)⟩
  suffices ∃ y, R y ∧ c y = c x ∧ ∀ i j, (i,j) ∈ l →
      (i < x → j < y) ∧ (x < i → y < j) by
    obtain ⟨y,m,p,b⟩ := this
    have iff (i j : Index) (n : (i,j) ∈ l) : (j < y ↔ i < x) ∧ (y < j ↔ x < i) := by
      rcases LinearOrder.trichotomy i x with u|e|v
      · exact ⟨iff_of_true (b i j n |>.1 u) u,
          iff_of_false (not_lt.mpr (Preorder.le_of_lt ((b i j n).1 u)))
            (not_lt.mpr (Preorder.le_of_lt u))⟩
      · cases e; exact False.elim (known ⟨j,n⟩)
      exact ⟨iff_of_false (not_lt.mpr (Preorder.le_of_lt ((b i j n).2 v)))
          (not_lt.mpr (Preorder.le_of_lt v)),iff_of_true ((b i j n).2 v) v⟩
    refine ⟨y,m,?_,?_⟩
    · intro i j n
      rcases List.mem_cons.mp n with e|k
      · cases e; exact p
      exact ok.paint _ _ k
    intro i j n u v k
    rcases List.mem_cons.mp n with e|n <;> rcases List.mem_cons.mp k with f|k
    · cases e; cases f; exact iff_of_false (Index.irrefl _) (Index.irrefl _)
    · cases e; exact (iff _ _ k).2
    · cases f; exact (iff _ _ n).1
    exact ok.order _ _ n _ _ k
  rcases bound (· ≤ ·) IsLinearOrder.le_total (fun _ _ _ => le_trans) l (· < x) with
    a|⟨u,v,m,b,t⟩ <;>
    rcases bound (fun i j => j ≤ i) (fun i j => IsLinearOrder.le_total j i)
      (fun _ _ _ h k => le_trans k h) l (x < ·) with d|⟨w,z,n,e,s⟩
  · obtain ⟨y,h,p⟩ := rich.any (c x)
    exact ⟨y,h,p,fun i j k => ⟨fun q => False.elim (a i j k q),fun q => False.elim (d i j k q)⟩⟩
  · obtain ⟨y,h,f,p⟩ := rich.below z (inR _ _ n) (c x)
    exact ⟨y,h,p,fun i j k => ⟨fun q => False.elim (a i j k q),
      fun q => Preorder.lt_of_lt_of_le f (s _ _ k q)⟩⟩
  · obtain ⟨y,h,f,p⟩ := rich.above v (inR _ _ m) (c x)
    exact ⟨y,h,p,fun i j k => ⟨fun q => Preorder.lt_of_le_of_lt (t _ _ k q) f,
      fun q => False.elim (d i j k q)⟩⟩
  obtain ⟨y,h,f,g,p⟩ := rich.between v z (inR _ _ m) (inR _ _ n)
    ((ok.order _ _ m _ _ n).mpr (Preorder.lt_trans b e)) (c x)
  exact ⟨y,h,p,fun i j k => ⟨fun q => Preorder.lt_of_le_of_lt (t _ _ k q) f,
    fun q => Preorder.lt_of_lt_of_le g (s _ _ k q)⟩⟩

theorem swap (ok : Matches c l) : Matches c (l.map Prod.swap) := by
  have flip (i j : Index) (m : (i,j) ∈ l.map Prod.swap) : (j,i) ∈ l := by
    obtain ⟨⟨_,_⟩,n,e⟩ := List.mem_map.mp m
    cases e; exact n
  exact ⟨fun _ _ n => (ok.paint _ _ (flip _ _ n)).symm,
    fun _ _ n _ _ k => (ok.order _ _ (flip _ _ n) _ _ (flip _ _ k)).symm⟩

theorem step (h : Index.painted c) (ok : Matches c l) (x : Index) :
    ∃ t, Matches c t ∧ l ⊆ t ∧ (∃ y, (x,y) ∈ t) ∧ ∃ y, (y,x) ∈ t := by
  obtain ⟨y,_,a⟩ := place (total h) ok (fun _ _ _ => trivial) x
  obtain ⟨z,_,b⟩ := place (total h) (swap a) (fun _ _ _ => trivial) x
  have k := swap b
  simp only [List.map_cons,List.map_map,show (Prod.swap (α:=Index) (β:=Index)) ∘ Prod.swap =
    id from rfl,List.map_id,Prod.swap_prod_mk] at k
  exact ⟨_,k,fun _ m => .tail _ (.tail _ m),⟨y,.tail _ (.head _)⟩,⟨z,.head _⟩⟩

theorem extendAuto (h : Index.painted c) (ok : Matches c l) :
    ∃ σ : Auto c, ∀ i j, (i,j) ∈ l → σ.toFun i = j := by
  obtain ⟨code,inj⟩ := Index.countable
  let atN (n : Nat) : Index := if m : ∃ x, code x = n then m.choose else ⟨[]⟩
  have read (x : Index) : atN (code x) = x := by
    have w : ∃ y, code y = code x := ⟨x,rfl⟩
    simp only [atN,dif_pos w]
    exact inj _ _ w.choose_spec
  let next (n : Nat) (t : {t : Pairs // Matches c t}) : {t : Pairs // Matches c t} :=
    ⟨_,(step h t.property (atN n)).choose_spec.1⟩
  let seq : Nat → {t : Pairs // Matches c t} := Nat.rec ⟨l,ok⟩ next
  let v (n : Nat) := (seq n).val
  have link (n : Nat) : v n ⊆ v (n+1) ∧ (∃ y, (atN n,y) ∈ v (n+1)) ∧
      ∃ y, (y,atN n) ∈ v (n+1) := (step h (seq n).property (atN n)).choose_spec.2
  have inc (n m : Nat) (nm : n ≤ m) : v n ⊆ v m := by
    induction nm with
    | refl => exact fun _ u => u
    | step _ ih => exact fun _ u => (link _).1 (ih u)
  let rel (i j : Index) := ∃ n, (i,j) ∈ v n
  have paired (x : Index) : (∃ y, rel x y) ∧ ∃ y, rel y x := by
    obtain ⟨_,⟨y,a⟩,z,b⟩ := link (code x)
    rw [read] at a b
    exact ⟨⟨y,code x+1,a⟩,z,code x+1,b⟩
  have ord {i j x y : Index} (a : rel i j) (b : rel x y) : j < y ↔ i < x := by
    obtain ⟨n,m⟩ := a
    obtain ⟨u,t⟩ := b
    exact (seq (n+u)).property.order _ _ (inc n _ (by omega) m) _ _ (inc u _ (by omega) t)
  have uniq {i j x y : Index} (a : rel i j) (b : rel x y) : i = x ↔ j = y := by
    constructor
    · rintro rfl
      exact le_antisymm (not_lt.mp (fun t => Index.irrefl _ ((ord b a).mp t)))
        (not_lt.mp (fun t => Index.irrefl _ ((ord a b).mp t)))
    rintro rfl
    exact le_antisymm (not_lt.mp (fun t => Index.irrefl _ ((ord b a).mpr t)))
      (not_lt.mp (fun t => Index.irrefl _ ((ord a b).mpr t)))
  let f x := (paired x).1.choose
  let g x := (paired x).2.choose
  have a (x : Index) : rel x (f x) := (paired x).1.choose_spec
  have b (x : Index) : rel (g x) x := (paired x).2.choose_spec
  refine ⟨⟨f,g,fun i => (uniq (b _) (a i)).mpr rfl,fun i => (uniq (a _) (b i)).mp rfl,
    fun i j => ord (a i) (a j),?_⟩,fun i j m => (uniq (a i) (show rel i j from ⟨0,m⟩)).mp rfl⟩
  intro i
  obtain ⟨n,m⟩ := a i
  exact (seq n).property.paint _ _ m

end Back

theorem move (h : Index.painted c) (J : Window) (xs : List Index) :
    ∃ σ : Auto c, ∀ i ∈ xs, J.In (σ.toFun i) := by
  suffices ∃ l : Back.Pairs, Back.Matches c l ∧ (∀ i j, (i,j) ∈ l → J.In j) ∧
      ∀ i ∈ xs, ∃ j, (i,j) ∈ l by
    obtain ⟨l,ok,inJ,m⟩ := this
    obtain ⟨σ,t⟩ := Back.extendAuto h ok
    refine ⟨σ,fun i k => ?_⟩
    obtain ⟨j,n⟩ := m i k
    rw [t _ _ n]
    exact inJ i j n
  induction xs with
  | nil => exact ⟨[],⟨by simp,by simp⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨l,ok,inJ,m⟩ := ih
    obtain ⟨y,b,t⟩ := Back.place (Back.localRich h J) ok inJ x
    refine ⟨_,t,?_,List.forall_mem_cons.mpr ⟨⟨_,.head _⟩,?_⟩⟩
    · intro i j k
      rcases List.mem_cons.mp k with e|k
      · cases e; exact b
      exact inJ _ _ k
    intro i k
    obtain ⟨j,n⟩ := m i k
    exact ⟨j,.tail _ n⟩

end EH26.Frame.Cell48
