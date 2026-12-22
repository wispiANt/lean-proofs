module

public import EH26.Read52

/-! The physical order of the old observations agrees with the
storage order, including the backward traversal case. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Lead52
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Sweep50.Witnesses D) (cs : List B)
open Cert50 Linear Sweep51 Option50

abbrev Selection (D : Ready P) (cs : List B) :=
  {xs : List Index // Increasing xs ∧ xs.map (Profile50.colors D) = cs}

theorem len (x : Selection D cs) : x.val.length = cs.length := by
  simpa using congrArg List.length x.property.2

def atRole (x : Selection D cs) (r : Fin cs.length) := x.val.get (r.cast (len cs x).symm)

theorem label (x : Selection D cs) (r : Fin cs.length) :
    Profile50.colors D (atRole cs x r) = cs.get r := by
  have h := congrArg (fun l => l[r.val]?) x.property.2
  simpa [atRole,List.getElem?_eq_getElem,show r.val < x.val.length by rw [len]; exact r.isLt]
    using h

def pick (x : Selection D cs) : Pick D cs.get :=
  visit D cs.get x.val (len cs x) x.property.1 (label cs x)

theorem tape_eq (x : Selection D cs) :
    List.ofFn (tapes D cs.get (pick cs x)) = x.val.map (active D) := by
  have eq : List.ofFn (atRole cs x) = x.val := by
    apply List.ext_getElem <;> simp [atRole,len cs x]
  have h := congrArg (List.map (active D)) eq
  rw [← h]
  apply List.ext_getElem <;> simp <;> intros <;> rfl

theorem col_eq (x : Selection D cs) (r : Fin cs.length)
    (j : Fin (P.layout.dim (cs.get r))) :
    let f := diagonal w.U
    let lcol := Cert50.vector (localU D f (direction l.back (atRole cs x r)))
    lcol[j.val]? = some ((embedded f).apply (val (U D cs.get (pick cs x) r j))) := by
  intro f lcol
  let i := direction l.back (atRole cs x r)
  have e : P.N.r.color i = cs.get r := label cs x r
  unfold lcol localU
  change (Cert50.vector (weights D f (D.blocks.plan.visit i) (P.N.r.color i)))[j.val]? = _
  rw [e]
  have t := map_vector D (identityMap P.N.F) f (D.blocks.plan.visit i) (cs.get r)
  change (Cert50.vector (weights D (chainMap (identityMap P.N.F) f) (D.blocks.plan.visit i) (cs.get r)))[j.val]? = _
  rw [← t]
  simp [Cert50.vector] <;> rfl

variable (ps : Polys P) (a : Entries (Group (w.U.Power P.N.F)))
def packed (x : Selection D cs) :=
  let e := (scheme w ps).store l.back a
  e.common ++ x.val.flatMap e.site

end EH26.Frame.Lead52
