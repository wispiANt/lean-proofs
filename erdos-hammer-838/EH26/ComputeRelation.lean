module

public import EH26.ComputeMachine

/-! The logical relation between machine values and Lean values.

A relation `R : Val → α → Prop` says which values represent which elements
of `α`. A value represents a Lean function when it halts on every
representative of an argument, with a representative of the result. Types
and proofs carry no content: a relation for a type argument is supplied by
the statement, and every value represents a proof. -/

@[expose] public section
namespace EH26.ComputeRelation
open ComputeMachine

/-- Function value `f` applied to `a` returns `w`. -/
def App : Val → Val → Val → Prop
  | .clo d b, a, w => Ev (.node a (.node (.clo d b) d)) b w
  | _, _, _ => False

/-- Program `c` in environment `e` returns a representative of `x`. -/
def Rz {α : Sort u} (e : Val) (c : Code) (R : Val → α → Prop) (x : α) : Prop :=
  ∃ v, Ev e c v ∧ R v x

/-- Proofs have no computational content. -/
def Any (α : Sort u) : Val → α → Prop := fun _ _ => True

/-- Dependent functions on data. -/
def Fn {A : Sort u} {B : A → Sort v} (Ra : Val → A → Prop) (Rb : ∀ x, Val → B x → Prop) :
    Val → (∀ x, B x) → Prop :=
  fun v f => ∀ a x, Ra a x → ∃ w, App v a w ∧ Rb x w (f x)

/-- Functions of a type or type family. `Q x` is the type of relations
interpreting the family `x`. The passed value is ignored. -/
def FnK {K : Sort u} {B : K → Sort v} (Q : K → Sort w) (Rb : ∀ x, Q x → Val → B x → Prop) :
    Val → (∀ x, B x) → Prop :=
  fun v f => ∀ a x (r : Q x), ∃ w, App v a w ∧ Rb x r w (f x)

variable {e : Val}

theorem Rz.var {α : Sort u} {R : Val → α → Prop} {x : α} (i : Nat) (h : R (look e i) x) :
    Rz e (.var i) R x := ⟨_,.var i,h⟩

theorem Rz.erase {α : Sort u} (x : α) : Rz e .leaf (Any α) x := ⟨_,.leaf,trivial⟩

theorem Rz.app {A : Sort u} {B : A → Sort v} {Ra : Val → A → Prop}
    {Rb : ∀ x, Val → B x → Prop} {f : ∀ x, B x} {a : A} {cf ca : Code}
    (hf : Rz e cf (Fn Ra Rb) f) (ha : Rz e ca Ra a) : Rz e (.app cf ca) (Rb a) (f a) := by
  obtain ⟨v,ef,h⟩ := hf
  obtain ⟨u,ea,k⟩ := ha
  obtain ⟨w,p,r⟩ := h u a k
  cases v with
  | clo d b => exact ⟨w,.app ef ea p,r⟩
  | leaf => exact p.elim
  | node => exact p.elim

theorem Rz.appK {K : Sort u} {B : K → Sort v} {Q : K → Sort w}
    {Rb : ∀ x, Q x → Val → B x → Prop} {f : ∀ x, B x} {cf : Code}
    (hf : Rz e cf (FnK Q Rb) f) (a : K) (r : Q a) : Rz e (.app cf .leaf) (Rb a r) (f a) := by
  obtain ⟨v,ef,h⟩ := hf
  obtain ⟨w,p,q⟩ := h .leaf a r
  cases v with
  | clo d b => exact ⟨w,.app ef .leaf p,q⟩
  | leaf => exact p.elim
  | node => exact p.elim

theorem Rz.lam {A : Sort u} {B : A → Sort v} {Ra : Val → A → Prop}
    {Rb : ∀ x, Val → B x → Prop} {f : ∀ x, B x} {c : Code}
    (h : ∀ s a x, Ra a x → Rz (.node a (.node s e)) c (Rb x) (f x)) :
    Rz e (.lam c) (Fn Ra Rb) f :=
  ⟨_,.lam,fun a x r => h _ a x r⟩

theorem Rz.lamK {K : Sort u} {B : K → Sort v} {Q : K → Sort w}
    {Rb : ∀ x, Q x → Val → B x → Prop} {f : ∀ x, B x} {c : Code}
    (h : ∀ s a x (r : Q x), Rz (.node a (.node s e)) c (Rb x r) (f x)) :
    Rz e (.lam c) (FnK Q Rb) f :=
  ⟨_,.lam,fun a x r => h _ a x r⟩

/-- Local definitions. -/
theorem Rz.bind {A : Sort u} {B : Sort v} {Ra : Val → A → Prop} {Rb : Val → B → Prop}
    {a : A} {b : B} {ca c : Code} (ha : Rz e ca Ra a)
    (h : ∀ s v, Ra v a → Rz (.node v (.node s e)) c Rb b) : Rz e (.app (.lam c) ca) Rb b := by
  obtain ⟨u,ea,k⟩ := ha
  obtain ⟨w,p,r⟩ := h (.clo e c) u k
  exact ⟨w,.app .lam ea p,r⟩

/-- A recursive call through the function's own value. -/
theorem Rz.self {A : Sort u} {B : Sort v} {Ra : Val → A → Prop} {Rb : Val → B → Prop}
    {x : A} {y : B} {s : Val} {cs ca : Code} (hs : Ev e cs s) (ha : Rz e ca Ra x)
    (h : ∀ a, Ra a x → ∃ w, App s a w ∧ Rb w y) : Rz e (.app cs ca) Rb y := by
  obtain ⟨u,ea,k⟩ := ha
  obtain ⟨w,p,r⟩ := h u k
  cases s with
  | clo d b => exact ⟨w,.app hs ea p,r⟩
  | leaf => exact p.elim
  | node => exact p.elim

theorem Rz.elim {A : Sort u} {R : Val → A → Prop} {x : A} {c : Code} {P : Prop}
    (h : Rz e c R x) (k : ∀ v, Ev e c v → R v x → P) : P :=
  let ⟨v,ev,r⟩ := h; k v ev r

/-! ## Constructors, projections and case analysis -/

def fstC (c : Code) : Code := .cse c .leaf (.var 0)
def sndC (c : Code) : Code := .cse c .leaf (.var 1)

/-- Field `i` of a listed tuple. -/
def fld : Nat → Code → Code
  | 0, c => fstC c
  | i+1, c => fld i (sndC c)

def nth : Nat → List Val → Val
  | _, [] => .leaf
  | 0, v::_ => v
  | i+1, _::vs => nth i vs

theorem evFld {c : Code} (i : Nat) (vs : List Val) (h : Ev e c (tup vs)) :
    Ev e (fld i c) (nth i vs) := by
  induction i generalizing c vs with
  | zero =>
    cases vs with
    | nil => exact .onLeaf h .leaf
    | cons v vs => exact .onNode h (.var 0)
  | succ i ih =>
    cases vs with
    | nil =>
      have := ih (c:=sndC c) [] (.onLeaf h .leaf)
      cases i <;> exact this
    | cons v vs => exact ih vs (.onNode h (.var 1))

theorem Rz.fld {α : Sort u} {R : Val → α → Prop} {x : α} {c : Code} (i : Nat) (vs : List Val)
    (h : Ev e c (tup vs)) (r : R (nth i vs) x) : Rz e (fld i c) R x := ⟨_,evFld i vs h,r⟩

theorem evPayload {c : Code} {j : Nat} {vs : List Val} (h : Ev e c (con j vs)) :
    Ev e (sndC c) (tup vs) := .onNode h (.var 1)

/-- A natural number constant. -/
def numC : Nat → Code
  | 0 => .leaf
  | n+1 => .node (numC n) .leaf

theorem evNum (n : Nat) : Ev e (numC n) (num n) := by
  induction n with
  | zero => exact .leaf
  | succ n ih => exact .node ih .leaf

def tupC : List Code → Code
  | [] => .leaf
  | c::cs => .node c (tupC cs)
def conC (j : Nat) (cs : List Code) : Code := .node (numC j) (tupC cs)

inductive All (e : Val) : List Code → List Val → Prop where
  | nil : All e [] []
  | cons {c : Code} {v : Val} {cs : List Code} {vs : List Val} :
      Ev e c v → All e cs vs → All e (c::cs) (v::vs)

theorem evCon {cs : List Code} {vs : List Val} (j : Nat) (h : All e cs vs) :
    Ev e (conC j cs) (con j vs) := by
  refine .node (evNum j) ?_
  induction h with
  | nil => exact .leaf
  | cons h _ ih => exact .node h ih

/-- Select a branch by a constructor number. -/
def sel : List Code → Code
  | [] => .leaf
  | b::bs => .cse (.var 0) b (sel bs)
def dispatch (s : Code) (bs : List Code) : Code := .cse s .leaf (sel bs)

def nthC : Nat → List Code → Code
  | _, [] => .leaf
  | 0, c::_ => c
  | i+1, _::cs => nthC i cs

/-- The environment of branch `j`. -/
def branch : Nat → Val → Val
  | 0, e => .node .leaf e
  | j+1, e => branch j (.node .leaf (.node (num (j+1)) e))

theorem evSel (j : Nat) (bs : List Code) {w : Val} (lt : j < bs.length)
    (h : Ev (branch j e) (nthC j bs) w) : Ev (.node (num j) e) (sel bs) w := by
  induction j generalizing bs e with
  | zero =>
    cases bs with
    | nil => cases lt
    | cons b bs => exact .onLeaf (.var 0) h
  | succ j ih =>
    cases bs with
    | nil => cases lt
    | cons b bs =>
      exact .onNode (.var 0) (ih bs (Nat.lt_of_succ_lt_succ lt) h)

theorem Rz.dispatch {α : Sort u} {R : Val → α → Prop} {x : α} {s : Code} (j : Nat)
    (vs : List Val) (bs : List Code) (hs : Ev e s (con j vs)) (lt : j < bs.length)
    (h : Rz (branch j (.node (tup vs) e)) (nthC j bs) R x) : Rz e (dispatch s bs) R x := by
  obtain ⟨w,ew,r⟩ := h
  exact ⟨w,.onNode hs (evSel j bs lt ew),r⟩

theorem Rz.mk {α : Sort u} {R : Val → α → Prop} {x : α} {c : Code} {v : Val}
    (h : Ev e c v) (r : R v x) : Rz e c R x := ⟨v,h,r⟩

theorem Rz.fix {A : Sort u} {B : A → Sort v} {Ra : Val → A → Prop}
    {Rb : ∀ x, Val → B x → Prop} {f : ∀ x, B x} {c : Code}
    (h : ∀ a x, Ra a x → ∃ w, App (.clo e c) a w ∧ Rb x w (f x)) :
    Rz e (.lam c) (Fn Ra Rb) f := ⟨_,.lam,h⟩

theorem Rz.select {α : Sort u} {R : Val → α → Prop} {x : α} {s : Code} {v : Val} (j : Nat)
    (vs : List Val) (bs : List Code) (hs : Ev e s v) (eq : v = con j vs) (lt : j < bs.length)
    (h : Rz (branch j (.node (tup vs) e)) (nthC j bs) R x) :
    Rz e (ComputeRelation.dispatch s bs) R x :=
  Rz.dispatch j vs bs (eq ▸ hs) lt h

theorem evTup {c : Code} {v : Val} (j : Nat) (vs : List Val) (h : Ev e c v)
    (eq : v = con j vs) : Ev e (sndC c) (tup vs) := evPayload (eq ▸ h)

/-! A structure may hide a type. Its representation then depends on a
relation for the hidden type, and `RzD` keeps that relation visible. -/

def RzD (e : Val) (c : Code) (P : Val → Prop) : Prop := ∃ v, Ev e c v ∧ P v

theorem RzD.mk {c : Code} {P : Val → Prop} {v : Val} (h : Ev e c v) (r : P v) : RzD e c P :=
  ⟨v,h,r⟩
theorem RzD.elim {c : Code} {P : Val → Prop} {Q : Prop} (h : RzD e c P)
    (k : ∀ v, Ev e c v → P v → Q) : Q := let ⟨v,ev,r⟩ := h; k v ev r

/-! ## Naturals -/

def RNat : Val → Nat → Prop := fun v n => v = num n

theorem Rz.num (n : Nat) : Rz e (numC n) RNat n := ⟨_,evNum n,rfl⟩

end EH26.ComputeRelation
