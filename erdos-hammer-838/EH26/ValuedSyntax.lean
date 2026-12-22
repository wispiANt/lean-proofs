module

public import EH26.TrajectoryGraph
public import EH26.ValuedHorner

/-! Reduced local tests. A zero argument contributes zero by an explicit
case split. Every other value occurs only inside integer linear forms. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

variable {A B : Type}

inductive Lin where
  | zero
  | var (i : Nat)
  | val (a : Term)
  | plus (x y : Lin)
  | scale (n : Int) (x : Lin)

def Lin.sub (x y : Lin) := x.plus (.scale (-1) y)

noncomputable def value (v : Valuation F G) (x : F) := if x = 0 then 0 else v.val x

noncomputable def Lin.eval (v : Valuation F G) (e : Env F) (u : Nat → G) : Lin → G
  | .zero => 0
  | .var i => u i
  | .val a => value v (a.eval (ops F) e)
  | .plus x y => x.eval v e u + y.eval v e u
  | .scale n x => n • x.eval v e u

inductive Test (A : Type) where
  | leaf (a : A)
  | ask (a : Term) (f : Sign → Test A)
  | lt (x : Lin) (yes no : Test A)

namespace Test

def bind (p : Test A) (f : A → Test B) : Test B :=
  match p with
  | .leaf a => f a
  | .ask a k => .ask a (fun s => bind (k s) f)
  | .lt x y n => .lt x (bind y f) (bind n f)

def less (x y : Lin) (a b : Test A) := lt (x.sub y) a b

noncomputable def run (v : Valuation F G) (e : Env F) (u : Nat → G) : Test A → A
  | .leaf a => a
  | .ask a f => run v e u (f (sign (a.eval (ops F) e)))
  | .lt x a b => if x.eval v e u < 0 then run v e u a else run v e u b

variable (v : Valuation F G) (e : Env F) (u : Nat → G)

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
@[simp] theorem bind_eq (p : Test A) (f : A → Test B) :
    run v e u (p.bind f) = run v e u (f (run v e u p)) := by
  induction p with
  | leaf => rfl
  | ask _ _ ih => exact ih _
  | lt x a b ha hb => simp only [bind,run,ha,hb]; split <;> rfl

omit [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem less_eq (x y : Lin) (a b : Test A) :
    run v e u (less x y a b) =
      if x.eval v e u < y.eval v e u then run v e u a else run v e u b := by
  rw [less,run,Lin.sub,Lin.eval,Lin.eval,IntModule.neg_zsmul,IntModule.one_zsmul]
  split <;> split <;> grind

def either (a b : Test Bool) := a.bind fun z => if z then .leaf true else b

theorem either_iff (a b : Test Bool) : run v e u (either a b) = true ↔
    run v e u a = true ∨ run v e u b = true := by
  unfold either
  rw [bind_eq]
  cases run v e u a <;> simp [run]

def both (a b : Test Bool) := a.bind fun z => if z then b else .leaf false

theorem both_iff (a b : Test Bool) : run v e u (both a b) = true ↔
    run v e u a = true ∧ run v e u b = true := by
  unfold both
  rw [bind_eq]
  cases run v e u a <;> simp [run]

def flip (a : Test Bool) := a.bind fun z => .leaf (!z)

theorem flip_iff (a : Test Bool) : run v e u (flip a) = true ↔
    ¬ run v e u a = true := by
  unfold flip
  rw [bind_eq]
  cases run v e u a <;> simp [run]

def ofTree : Tree A → Test A
  | .leaf a => .leaf a
  | .ask a f => .ask a fun s => ofTree (f s)

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem ofTree_eq (t : Tree A) :
    run v e u (ofTree t) = Tree.run (ringOps F).toGround e t := by
  induction t with
  | leaf => rfl
  | ask _ _ ih => exact ih _

end Test
end EH26.Valued
