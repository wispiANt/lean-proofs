module

public import EH26.Cell48

/-! Insert a disjoint open block, with strict margins, for
every point of the dense order. Encode left and right edges by 00
and 11 and terminate each address with 01. Arbitrary suffixes at two
different addresses retain the order of their addresses. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Place49
open Std Trajectory Gap45 Min47 Lean.Grind.Preorder

def address : List Bool → List Bool
  | [] => [false,true]
  | b::bs => b::b::address bs

theorem separate (x y : List Bool) (h : Index.below x y) (p q : List Bool) :
    Index.below (address x ++ p) (address y ++ q) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact False.elim h
    | cons b ys => cases b <;> simp_all [Index.below,address]
  | cons a xs ih =>
    cases y with
    | nil => cases a <;> simp_all [Index.below,address]
    | cons b ys =>
      cases a <;> cases b <;> simp [Index.below,address] at h ⊢ <;> exact ih _ h

def rev (i : Index) : Index := ⟨i.path.map (!·)⟩

theorem rev_twice (i : Index) : rev (rev i) = i := by
  cases i; simp [rev,Function.comp_def]

theorem rev_lt (i j : Index) (h : i < j) : rev j < rev i := by
  obtain ⟨x⟩ := i
  obtain ⟨y⟩ := j
  change Index.below x y at h
  change Index.below (y.map (!·)) (x.map (!·))
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact False.elim h
    | cons b ys => cases b <;> simp_all [Index.below]
  | cons a xs ih =>
    cases y with
    | nil => cases a <;> simp_all [Index.below]
    | cons b ys => cases a <;> cases b <;> simp [Index.below] at h ⊢ <;> exact ih _ h

def Inner (E J : Window) := J.a < E.a ∧ E.b < J.b

theorem Inner.incl {E J : Window} (h : Inner E J) {x : Index} (m : E.In x) : J.In x :=
  ⟨Lean.Grind.Preorder.lt_trans h.1 m.1,Lean.Grind.Preorder.lt_trans m.2 h.2⟩

theorem Inner.trans {A B D : Window} (h : Inner A B) (k : Inner B D) : Inner A D :=
  ⟨Lean.Grind.Preorder.lt_trans k.1 h.1,Lean.Grind.Preorder.lt_trans h.2 k.2⟩

theorem spread (J : Window) : ∃ E : Index → Window, (∀ i, Inner (E i) J) ∧
    ∀ i j, i < j → (E i).b < (E j).a := by
  obtain ⟨p,h⟩ := Index.cone _ _ J.lt
  let lo (i : Index) : Index := ⟨address i.path ++ [false]⟩
  let hi (i : Index) : Index := ⟨address i.path ++ [true]⟩
  have lt (i : Index) : lo i < hi i := (reflects (address i.path) ⟨[false]⟩ ⟨[true]⟩).mpr rfl
  exact ⟨fun i => ⟨copy p (lo i),copy p (hi i),(reflects p _ _).mpr (lt i)⟩,
    fun i => ⟨(h (lo i).path).1,(h (hi i).path).2⟩,
    fun i j k => (reflects p _ _).mpr (separate _ _ k _ _)⟩

theorem split (J : Window) :
    ∃ L R : Window, Inner L J ∧ Inner R J ∧ L.b < R.a := by
  obtain ⟨E,h,t⟩ := spread J
  exact ⟨_,_,h _,h _,t ⟨[false]⟩ ⟨[true]⟩ rfl⟩

/-- The index order is traversal order. The extra cell is indexed by
none. Each pivot has a choice of representatives for all colors. -/
structure Plan {C : Type} (c : Index → C) (J : Window) where
  refs : Window
  reserve : Window
  active : Window
  rIn : Inner refs J
  bIn : Inner reserve J
  aIn : Inner active J
  rb : refs.b < reserve.a
  ba : reserve.b < active.a
  ref : C → Index
  reference : ∀ b, refs.In (ref b) ∧ c (ref b) = b
  block : Option Index → Window
  reserved : ∀ i, Inner (block i) reserve
  backwards : ∀ i j : Index, i < j → (block (some j)).b < (block (some i)).a
  initial : ∀ i, (block (some i)).b < (block none).a
  slot : Index → Window
  localSlot : ∀ i, Inner (slot i) active
  forward : ∀ i j, i < j → (slot i).b < (slot j).a
  alt : Index → C → Index
  choice : ∀ i b, (slot i).In (alt i b) ∧ c (alt i b) = b

variable {C : Type} {c : Index → C} {J : Window}

theorem plan (paint : Index.painted c) (J : Window) : Nonempty (Plan c J) := by
  obtain ⟨l,a,hl,ha,la⟩ := split J
  obtain ⟨r,b,hr,hb,rb⟩ := split l
  obtain ⟨w,e,hw,he,we⟩ := split b
  obtain ⟨E,iE,ord⟩ := spread w
  obtain ⟨U,iU,act⟩ := spread a
  have pick (T : Window) (k : C) : ∃ x, T.In x ∧ c x = k := by
    obtain ⟨x,m,n,t⟩ := paint.1 _ _ T.lt k
    exact ⟨x,⟨m,n⟩,t⟩
  exact ⟨r,b,a,hr.trans hl,hb.trans hl,ha,rb,Lean.Grind.Preorder.lt_trans hb.2 la,
    fun k => (pick r k).choose,fun k => (pick r k).choose_spec,
    (fun i => i.elim e (fun j => E (rev j))),
    (fun | none => he | some i => (iE (rev i)).trans hw),
    fun i j h => ord _ _ (rev_lt i j h),fun i => Lean.Grind.Preorder.lt_trans (iE (rev i)).2 we,
    U,iU,act,fun i k => (pick (U i) k).choose,fun i k => (pick (U i) k).choose_spec⟩

namespace Plan
variable (P : Plan c J)

def visit (i : Index) := P.alt i (c i)

theorem label (i : Index) : c (P.visit i) = c i := (P.choice i _).2

theorem room (i : Index) : (P.slot i).In (P.visit i) := (P.choice i _).1

theorem alternative (i : Index) (b : C) : J.In (P.alt i b) :=
  P.aIn.incl ((P.localSlot i).incl (P.choice i b).1)

theorem ordered (i j : Index) (h : i < j) (a b : C) : P.alt i a < P.alt j b :=
  Lean.Grind.Preorder.lt_trans (P.choice i a).1.2
    (Lean.Grind.Preorder.lt_trans (P.forward i j h) (P.choice j b).1.1)

end Plan

end EH26.Frame.Place49
