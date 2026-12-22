module

public import EH26.Place49Cuts

/-! Moving a nonprincipal gap and fixing finite supports.
Back-and-forth as in Cell48Order, with each one-point extension
restricted to the corresponding side of the target cut. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Place49
open Std Trajectory Gap45 Cell48 Cell48.Back
open Lean.Grind.Preorder (lt_trans)
open scoped Classical
variable {C : Type} {c : Index → C} {p q : Index → Prop} {l : Pairs}

theorem Gap.lt (gp : Gap p) {x y : Index} (h : p x) (k : ¬p y) : x < y := by
  rcases Lean.Grind.LinearOrder.trichotomy x y with t|rfl|t
  · exact t
  · exact False.elim (k h)
  exact False.elim (k (gp.lower _ _ t h))

theorem afterGap (gp : Gap p) (l : List Index) :
    ∃ J : Window, (∀ i, p i → i < J.a) ∧ ∀ i ∈ l, p i ∨ J.b < i := by
  suffices ∃ b, ¬p b ∧ ∀ i ∈ l, p i ∨ b < i by
    obtain ⟨b,n,h⟩ := this
    obtain ⟨a,t,m⟩ := gp.noFirst b n
    exact ⟨⟨a,b,t⟩,fun _ k => gp.lt k m,h⟩
  induction l with
  | nil =>
    obtain ⟨x,h⟩ := gp.high
    exact ⟨x,h,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,n,h⟩ := ih
    by_cases k : p x ∨ b < x
    · exact ⟨b,n,List.forall_mem_cons.mpr ⟨k,h⟩⟩
    obtain ⟨a,t,m⟩ := gp.noFirst x (fun w => k (.inl w))
    exact ⟨a,m,List.forall_mem_cons.mpr ⟨.inr t,fun i u =>
      (h i u).imp_right (Lean.Grind.Preorder.lt_trans (lt_of_lt_of_le t (not_lt.mp (fun z => k (.inr z)))))⟩⟩

theorem Gap.side (gq : Gap q) (paint : Index.painted c) (P : Prop) :
    Rich c (fun y => P ↔ q y) := by
  by_cases h : P
  · simp only [h,true_iff]
    refine ⟨?_,?_,?_,?_⟩
    · intro x m a
      obtain ⟨y,_,t,_,k,_⟩ := paint.2 x a
      exact ⟨y,gq.lower _ _ t m,t,k⟩
    · intro x m a
      obtain ⟨z,t,k⟩ := gq.noLast _ m
      obtain ⟨y,u,v,e⟩ := paint.1 _ _ t a
      exact ⟨y,gq.lower _ _ v k,u,e⟩
    · intro x y _ n t a
      obtain ⟨z,u,v,e⟩ := paint.1 _ _ t a
      exact ⟨z,gq.lower _ _ v n,u,v,e⟩
    · intro a
      obtain ⟨x,m⟩ := gq.low
      obtain ⟨y,_,t,_,k,_⟩ := paint.2 x a
      exact ⟨y,gq.lower _ _ t m,k⟩
  simp only [h,false_iff]
  refine ⟨?_,?_,?_,?_⟩
  · intro x m a
    obtain ⟨z,t,k⟩ := gq.noFirst _ m
    obtain ⟨y,u,v,e⟩ := paint.1 _ _ t a
    exact ⟨y,fun w => k (gq.lower _ _ u w),v,e⟩
  · intro x m a
    obtain ⟨_,y,_,t,_,k⟩ := paint.2 x a
    exact ⟨y,fun w => m (gq.lower _ _ t w),t,k⟩
  · intro x y m _ t a
    obtain ⟨z,u,v,e⟩ := paint.1 _ _ t a
    exact ⟨z,fun w => m (gq.lower _ _ u w),u,v,e⟩
  · intro a
    obtain ⟨x,m⟩ := gq.high
    obtain ⟨_,y,_,t,_,k⟩ := paint.2 x a
    exact ⟨y,fun w => m (gq.lower _ _ t w),k⟩

structure Aligned (c : Index → C) (p q : Index → Prop) (l : Pairs) : Prop extends Matches c l where
  side : ∀ i j, (i,j) ∈ l → (p i ↔ q j)

theorem Aligned.swap (ok : Aligned c p q l) : Aligned c q p (l.map Prod.swap) := by
  refine ⟨Back.swap ok.toMatches,?_⟩
  intro i j m
  obtain ⟨⟨_,_⟩,n,e⟩ := List.mem_map.mp m
  cases e
  exact (ok.side _ _ n).symm

theorem placeSide (paint : Index.painted c) (gp : Gap p) (gq : Gap q)
    (ok : Aligned c p q l) (x : Index) : ∃ y, Aligned c p q ((x,y)::l) := by
  let u := l.filter (fun a => decide (p x ↔ p a.1))
  have sub : u ⊆ l := List.filter_sublist.subset
  have a : Matches c u := ⟨fun _ _ h => ok.paint _ _ (sub h),
    fun _ _ h _ _ k => ok.order _ _ (sub h) _ _ (sub k)⟩
  have b (i j : Index) (m : (i,j) ∈ u) : p x ↔ q j :=
    (of_decide_eq_true (List.mem_filter.mp m).2 : p x ↔ p i).trans (ok.side i j (sub m))
  obtain ⟨y,t,v⟩ := Back.place (gq.side paint (p x)) a b x
  have ord (i j : Index) (m : (i,j) ∈ l) : (j < y ↔ i < x) ∧ (y < j ↔ x < i) := by
    by_cases k : p x ↔ p i
    · have z : (i,j) ∈ (x,y)::u := .tail _ (List.mem_filter.mpr ⟨m,decide_eq_true k⟩)
      exact ⟨v.order _ _ z _ _ (.head _),v.order _ _ (.head _) _ _ z⟩
    have s := ok.side _ _ m
    by_cases hx : p x
    · have n : ¬ p i := fun h => k (iff_of_true hx h)
      have r := gq.lt (t.mp hx) (mt s.mpr n)
      have w := gp.lt hx n
      exact ⟨iff_of_false (not_lt.mpr (le_of_lt r)) (not_lt.mpr (le_of_lt w)),iff_of_true r w⟩
    have n : p i := Classical.byContradiction fun h => k (iff_of_false hx h)
    have r := gq.lt (s.mp n) (mt t.mpr hx)
    have w := gp.lt n hx
    exact ⟨iff_of_true r w,iff_of_false (not_lt.mpr (le_of_lt r)) (not_lt.mpr (le_of_lt w))⟩
  refine ⟨y,⟨?_,?_⟩,?_⟩
  · intro i j m
    rcases List.mem_cons.mp m with e|m
    · cases e; exact v.paint _ _ (.head _)
    exact ok.paint _ _ m
  · intro i j n u v k
    rcases List.mem_cons.mp n with e|n <;> rcases List.mem_cons.mp k with f|k
    · cases e; cases f; exact iff_of_false (Index.irrefl _) (Index.irrefl _)
    · cases e; exact (ord _ _ k).2
    · cases f; exact (ord _ _ n).1
    exact ok.order _ _ n _ _ k
  intro i j m
  rcases List.mem_cons.mp m with e|m
  · cases e; exact t
  exact ok.side _ _ m

theorem stepBoth (h : Index.painted c) (gp : Gap p) (gq : Gap q)
    (ok : Aligned c p q l) (x : Index) :
    ∃ t, Aligned c p q t ∧ l ⊆ t ∧ (∃ y, (x,y) ∈ t) ∧ ∃ y, (y,x) ∈ t := by
  obtain ⟨y,a⟩ := placeSide h gp gq ok x
  obtain ⟨z,b⟩ := placeSide h gq gp a.swap x
  have k := b.swap
  simp only [List.map_cons,List.map_map,show (Prod.swap (α:=Index) (β:=Index)) ∘ Prod.swap =
    id from rfl,List.map_id,Prod.swap_prod_mk] at k
  exact ⟨_,k,fun _ m => .tail _ (.tail _ m),⟨y,.tail _ (.head _)⟩,⟨z,.head _⟩⟩


theorem extendGap (h : Index.painted c) (gp : Gap p) (gq : Gap q) (ok : Aligned c p q l) :
    ∃ σ : Auto c, (∀ i j, (i,j) ∈ l → σ.toFun i = j) ∧ ∀ i, p i ↔ q (σ.toFun i) := by
  obtain ⟨code,inj⟩ := Index.countable
  let atN (n : Nat) : Index := if m : ∃ x, code x = n then m.choose else ⟨[]⟩
  have read (x : Index) : atN (code x) = x := by
    have w : ∃ y, code y = code x := ⟨x,rfl⟩
    simp only [atN,dif_pos w]
    exact inj _ _ w.choose_spec
  let next (n : Nat) (t : {t : Pairs // Aligned c p q t}) : {t : Pairs // Aligned c p q t} :=
    ⟨_,(stepBoth h gp gq t.property (atN n)).choose_spec.1⟩
  let seq : Nat → {t : Pairs // Aligned c p q t} := Nat.rec ⟨l,ok⟩ next
  let v (n : Nat) := (seq n).val
  have link (n : Nat) : v n ⊆ v (n+1) ∧ (∃ y, (atN n,y) ∈ v (n+1)) ∧
      ∃ y, (y,atN n) ∈ v (n+1) := (stepBoth h gp gq (seq n).property (atN n)).choose_spec.2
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
    fun i j => ord (a i) (a j),?_⟩,fun i j m => (uniq (a i) (show rel i j from ⟨0,m⟩)).mp rfl,?_⟩
  · intro i
    obtain ⟨n,m⟩ := a i
    exact (seq n).property.paint _ _ m
  intro i
  obtain ⟨n,m⟩ := a i
  exact (seq n).property.side _ _ m

theorem mapGap (paint : Index.painted c) (gp : Gap p) (gq : Gap q)
    (l : List Index) (fixed : ∀ i ∈ l, p i ↔ q i) :
    ∃ σ : Auto c, (∀ i ∈ l, σ.toFun i = i) ∧ ∀ i, p i ↔ q (σ.toFun i) := by
  let u : Pairs := l.map (fun i => (i,i))
  have diag (i j : Index) (m : (i,j) ∈ u) : i = j ∧ i ∈ l := by
    obtain ⟨x,n,e⟩ := List.mem_map.mp m
    cases e
    exact ⟨rfl,n⟩
  have a : Aligned c p q u := by
    refine ⟨⟨fun _ _ m => congrArg c (diag _ _ m).1.symm,?_⟩,?_⟩
    · intro i j m x y n
      rw [(diag _ _ m).1,(diag _ _ n).1]
    intro i j m
    rw [← (diag _ _ m).1]
    exact fixed i (diag _ _ m).2
  obtain ⟨σ,h,k⟩ := extendGap paint gp gq a
  exact ⟨σ,fun i m => h i i (List.mem_map.mpr ⟨i,m,rfl⟩),k⟩

end EH26.Frame.Place49
