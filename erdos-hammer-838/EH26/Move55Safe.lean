module

public import EH26.Move55Frame

/-! Protection at one earlier rank, using both frame graphs on the same tape. -/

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
local notation "ν" => Natural.value K
local notation "m" => P.m

def inMap (P : Placed s l c v iv J deg) :=
  raise (join (skipN P.m) (join (skipN P.N.vs.length) (skipN l.width))) P.m
def outMap (P : Placed s l c v iv J deg) :=
  join (skipN P.m) (raise (takeOut P) P.m)

def safeBody (b : B) (off : Nat) :=
  allRows (P.layout.dim b) fun r => allRows (P.layout.dim b) fun j =>
    let x := dot (fun k => Subst.term (outMap P) (slot (P.layout.D b r k)))
      (fun k => Subst.term (inMap P) (Term.mul (slot (P.layout.B b k j)) (factorTerm w b j)))
    quotient x (Subst.term (outMap P) (factorTerm w b r))
      (small (decide (r=j)) (off+r.val) (off+j.val))

def safeTest (b : B) (off : Nat) :=
  existsTuple m (existsTuple m
    (.both (.pure (Subst.apply (outMap P) (graph w)))
      (.both (.pure (Subst.apply (inMap P) (graph w))) (safeBody w b off))))

variable (f : Map P.N.F K) (i : Index) (ys : List K) (len : ys.length = P.N.vs.length)
  (z : Fin l.width → K) (ys' : List K) (len' : ys'.length = P.N.vs.length)
  (u : Nat → Group K) (off : Nat)
local notation "e₀" => Profile50.physical D w.samples.positions f i
local notation "E" => binders (binders (binders e₀ ys) (List.ofFn z)) ys'

include len len' in
theorem safe_iff (b : B) (a : Col (Group K) (P.layout.dim b))
    (hu : ∀ r : Fin (P.layout.dim b), u (off+r.val) = a r)
    (hy : Chart50.frame D f ys) (hy' : Chart50.frame D f ys') :
    (safeTest w b off).holds ν E u ↔
    Protects ν (EH26.Frame.compose (Chart50.forward D f b ys') (Chart50.inverse D f b ys)) a := by
  have ho (t t' : Fin m → K) : Subst.Realizes (outMap P)
      (binders (binders E (List.ofFn t')) (List.ofFn t))
      (binders (binders e₀ ys') (List.ofFn t')) :=
    joined (skip_ok _ _ List.length_ofFn) (raised_ok _ List.length_ofFn
      (takeOut_ok ys _ z ys' len' len))
  have hi (t t' : Fin m → K) : Subst.Realizes (inMap P)
      (binders (binders E (List.ofFn t')) (List.ofFn t))
      (binders (binders e₀ ys) (List.ofFn t)) :=
    raised_ok _ List.length_ofFn (joined (skip_ok _ _ List.length_ofFn)
      (joined (skip_ok _ ys' len') (skip_ok _ _ List.length_ofFn)))
  simp only [safeTest,existsTuple_iff,Valued.Formula.holds,Subst.holds (hi _ _),
    Subst.holds (ho _ _),graph_read w f i ys' len' hy',graph_read w f i ys len hy,
    exists_eq_left,exists_and_left]
  let t := Chart50.read D f ys
  let t' := Chart50.read D f ys'
  let G := binders (binders E (List.ofFn t')) (List.ofFn t)
  rw [safeBody,all_iff,Protects]
  apply forall_congr'
  intro r
  rw [all_iff]
  apply forall_congr'
  intro j
  have po := ho t t'
  have pi := hi t t'
  have fo := factor_read w f i ys' len' b r
  have fi := factor_read w f i ys len b j
  unfold named at fo fi
  have hn : (Subst.term (outMap P) (factorTerm w b r)).eval (ops K) G ≠ 0 := by
    rw [Subst.eval po,fo]; exact nonzero f ys' hy' b r
  dsimp only
  rw [quotient_iff _ _ _ _ _ hn,small_iff,hu,hu,Subst.eval po,fo,dot_ok]
  unfold G; simp only [Subst.eval po,Subst.eval pi,Term.eval,slot_ok,t,fi]
  unfold error EH26.Frame.compose Chart50.forward divideRows
  simp only [Lean.Grind.Semiring.mul_assoc,total_factor]
  rfl

end EH26.Frame.Move55
