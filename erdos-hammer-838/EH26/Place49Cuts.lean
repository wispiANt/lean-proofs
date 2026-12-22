module

public import EH26.Place49Order

/-! Interior nonprincipal cuts and the sequence of cuts.
Nested windows omit the n-th point at stage n. This avoids requiring
Dedekind completeness or arithmetic on real numbers. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Place49
open Std Trajectory Gap45 Min47
open Lean.Grind.Preorder (lt_trans)
open scoped Classical

structure Gap (p : Index → Prop) : Prop where
  low : ∃ x, p x
  high : ∃ x, ¬ p x
  lower : ∀ x y, x < y → p y → p x
  noLast : ∀ x, p x → ∃ y, x < y ∧ p y
  noFirst : ∀ y, ¬ p y → ∃ x, x < y ∧ ¬ p x

def Within (p : Index → Prop) (W : Window) :=
  (∀ i, i ≤ W.a → p i) ∧ ∀ i, p i → i < W.b

theorem avoid (x : Index) (J : Window) :
    ∃ E, Inner E J ∧ (x < E.a ∨ E.b < x) := by
  obtain ⟨L,R,l,r,h⟩ := split J
  by_cases k : x < R.a
  · exact ⟨R,r,.inl k⟩
  exact ⟨L,l,.inr (lt_of_lt_of_le h (not_lt.mp k))⟩

theorem gap (J : Window) : ∃ p, Gap p ∧ Within p J := by
  obtain ⟨code,inj⟩ := Index.countable
  let num (n : Nat) : Index := if h : ∃ i, code i = n then h.choose else J.a
  have read (x : Index) : num (code x) = x := by
    have e : ∃ i, code i = code x := ⟨x,rfl⟩
    simp only [num,dif_pos e]
    exact inj _ _ e.choose_spec
  let seq : Nat → Window := Nat.rec J (fun n W => (avoid (num n) W).choose)
  have step (n : Nat) : Inner (seq (n+1)) (seq n) ∧
      (num n < (seq (n+1)).a ∨ (seq (n+1)).b < num n) :=
    (avoid (num n) (seq n)).choose_spec
  have mono (n m : Nat) (e : n ≤ m) :
      (seq n).a ≤ (seq m).a ∧ (seq m).b ≤ (seq n).b := by
    induction e with
    | refl => exact ⟨le_refl _,le_refl _⟩
    | step k ih =>
      exact ⟨le_trans ih.1 (le_of_lt (step _).1.1),le_trans (le_of_lt (step _).1.2) ih.2⟩
  have cross (n m : Nat) : (seq n).a < (seq m).b :=
    lt_of_le_of_lt (mono n (n+m) (by omega)).1
      (lt_of_lt_of_le (seq _).lt (mono m (n+m) (by omega)).2)
  let p (x : Index) := ∃ n, x < (seq n).a
  have near (x : Index) (h : x ≤ J.a) : p x := ⟨1,lt_of_le_of_lt h (step 0).1.1⟩
  have far (x : Index) (h : p x) (m : Nat) : x < (seq m).b := by
    obtain ⟨n,l⟩ := h
    exact Lean.Grind.Preorder.lt_trans l (cross n m)
  refine ⟨p,⟨⟨J.a,near _ (le_refl _)⟩,⟨J.b,fun h => Index.irrefl _ (far _ h 0)⟩,
    ?_,?_,?_⟩,near,fun x h => far x h 0⟩
  · rintro x y t ⟨n,l⟩
    exact ⟨n,Lean.Grind.Preorder.lt_trans t l⟩
  · rintro x ⟨n,l⟩
    exact ⟨_,l,n+1,(step n).1.1⟩
  intro y h
  have k := (step (code y)).2
  rw [read] at k
  exact ⟨_,k.resolve_left (fun t => h ⟨code y+1,t⟩),fun t => Index.irrefl _ (far _ t (code y+1))⟩

theorem Gap.openLeft {p : Index → Prop} (g : Gap p) (i : Index) (h : p i) :
    ∃ J : Window, i < J.a ∧ ∀ k, J.In k → p k := by
  obtain ⟨j,u,m⟩ := g.noLast i h
  obtain ⟨l,v,n⟩ := g.noLast j m
  exact ⟨⟨j,l,v⟩,u,fun k t => g.lower k l t.2 n⟩

theorem chain (J : Window) :
    ∃ cuts : Nat → Index → Prop, (∀ n, Gap (cuts n) ∧ Within (cuts n) J) ∧
      (∀ n, Room (cuts n) (cuts (n+1))) ∧ ∃ z, ∀ i, i < z → cuts 0 i := by
  obtain ⟨E,h,t⟩ := spread J
  let point : Nat → Index := Nat.rec ⟨[]⟩ (fun _ i => copy [true] i)
  have inc (n : Nat) : point n < point (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (reflects [true] _ _).mpr ih
  obtain ⟨cuts,a⟩ := Classical.axiomOfChoice (fun n => gap (E (point n)))
  refine ⟨cuts,fun n => ⟨(a n).1,fun i k => (a n).2.1 i
      (le_trans k (le_of_lt (h _).1)),fun i k => Lean.Grind.Preorder.lt_trans ((a n).2.2 i k) (h _).2⟩,
    fun n => ?_,J.a,fun i k => (a 0).2.1 i (le_of_lt (Lean.Grind.Preorder.lt_trans k (h _).1))⟩
  have sep := t _ _ (inc n)
  refine ⟨fun i k => (a (n+1)).2.1 i (le_of_lt (Lean.Grind.Preorder.lt_trans ((a n).2.2 i k) sep)),
    ⟨⟨_,_,(h (point (n+1))).2⟩,fun i k => le_of_lt ((a _).2.2 i k)⟩,
    ⟨⟨_,_,sep⟩,fun i k => le_of_lt ((a _).2.2 i k),fun i k => (a _).2.1 i (le_of_lt k.2)⟩⟩

end EH26.Frame.Place49
