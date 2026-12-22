module

public import EH26.Move55Base

/-! Reading the moving frame and recovering the flattened input X on physical tapes. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D)
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]


open Initial54 Matrix54

local notation "m" => P.m
local notation "d" => P.N.vs.length
local notation "e₀" => Profile50.physical D w.samples.positions

def join (g h : Env Term) : Env Term := fun i j k => Subst.term g (h i j k)
omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem joined {g h : Env Term} {e e' e'' : Env K} (a : Subst.Realizes g e e')
    (b : Subst.Realizes h e' e'') : Subst.Realizes (join g h) e e'' :=
  fun i j k => (Subst.eval a _).trans (b i j k)

variable (f : Map P.N.F K) (i : Index) (ys : List K) (len : ys.length = P.N.vs.length)

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
include len in
theorem graph_read (frame : Chart50.frame D f ys) (t : Fin m → K) :
    (graph w).holds (ops K) (binders (binders (e₀ f i) ys) (List.ofFn t)) ↔
      t = Chart50.read D f ys := by
  obtain ⟨_,a,n,_⟩ := frame
  rw [graph_iff,funext_iff]
  apply forall_congr'
  intro j
  exact (w.auxiliary.matrix_eq j f i _ (Profile50.matches_physical D w.samples.positions f i _)
    ys len _).trans ((n j _).trans (by rw [Chart50.read,Fiber.value (n j)]))

def denom (D : Ready P) (f : Map P.N.F K) (ys : List K) :=
  divisors (rows P f) P.layout (Chart50.read D f ys) D.blocks.plan.ref

theorem nonzero (frame : Chart50.frame D f ys) (b : B) (r : Fin (P.layout.dim b)) :
    denom D f ys b r ≠ 0 := by
  obtain ⟨k,h⟩ := frame
  obtain ⟨a,n,pos,_⟩ := Review49.Ready.normal_decoded D f k ys h
  have e : Chart50.read D f ys = a := funext fun j => Fiber.value (n j)
  rw [denom,e]
  exact Lean.Grind.Preorder.ne_of_gt (pos b r)

def named (f : Map P.N.F K) (i : Index) (ys : List K) :=
  binders (binders (e₀ f i) ys) (List.ofFn (Chart50.read D f ys))

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
include len in
theorem factor_read (b : B) (r : Fin (P.layout.dim b)) :
    (factorTerm w b r).eval (ops K) (named w f i ys) = denom D f ys b r := by
  rw [named,factor_ok w _ ys len,factor,rawRef_eq]
  rfl

def takeOut (P : Placed s l c v iv J deg) :=
  raise (join (skipN l.width) (skipN P.N.vs.length)) P.N.vs.length

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem takeOut_ok (e : Env K) (z : Fin l.width → K) (ts : List K) (lt : ts.length = d)
    (hy : ys.length = d) :
    Subst.Realizes (takeOut P) (binders (binders (binders e ys) (List.ofFn z)) ts)
      (binders e ts) :=
  raised_ok ts lt (joined (skip_ok _ _ List.length_ofFn) (skip_ok _ ys hy))

def Xterm (s : Schedule A) (k : Nat) : Term :=
  match (cells s)[k]? with
  | some (a,b) => .var (a+1) 0 b
  | none => .int 0

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem X_ok (k : Nat) :
    (Xterm s k).eval (ops K) (e₀ f i) = (rows P f).X (D.blocks.plan.visit i) k := by
  obtain ⟨j,t,_,hx,_⟩ := Review49.Placed.source P
  change _ = f.map (P.N.r.X _ k)
  rw [Profile50.physical,Profile50.tape,Function.comp_apply,Profile50.involution]
  cases h : (cells s)[k]? with
  | none =>
    simp [Xterm,h,Term.eval,Subst.zero,hx,input,flat,Review49.map_zero]
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have mem := List.mem_of_getElem? h
    change _ = f.map (P.N.r.X _ k)
    simp only [Xterm,h,Term.eval,Field.Embedding.env,Trajectory.read,Profile50.word]
    simp [Trajectory.push,Profile50.restore,mem,hx,input,flat,h,(List.getElem?_of_mem mem).choose_spec]
    rfl

end EH26.Frame.Move55
