module

public import EH26.Matrix51Field
public import EH26.Pure51

/-! Uniform cell and matrix formulas at a varying point. The total
endpoint graph is used even at tuples outside the cell. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]
open Local51
variable {X : Type} {i : Index} {C : Params K} {E : X → Env K}
  {D : Ready P} {f : Map P.N.F K} {y y' : X → List K} {z : X → Nat → K}

namespace Data
variable (a : Data D f i C)
include a

theorem region (hy : Tuple C E y P.N.vs.length) :
    Def C E (fun x => Cert50.region D f (some i) (y x)) := by
  let e := f.env (ctx P.N.r (D.blocks.support (some i)))
  have ok (d j k : Nat) : Fn C E (fun x => binders e (y x) d j k) := by
    rcases binder_entry e _ hy.1 d j k with h|h|h
    · rw [show (fun x => binders e (y x) d j k) = (fun _ => 0) from funext h]
      exact Fn.zero
    · rw [show (fun x => binders e (y x) d j k) =
        (fun x => (y x)[d]?.getD 0) from funext h]
      exact hy.2 d
    rw [show (fun x => binders e (y x) d j k) =
      (fun _ => e (d-P.N.vs.length) j k) from funext h]
    exact Fn.const _ (a.block _ _ _)
  exact (pureDef D.blocks.formula (fun x => binders e (y x)) ok).congr
    (fun x => ⟨fun t => ⟨hy.1 x,t⟩,fun t => t.2⟩)

theorem read (hy : Tuple C E y P.N.vs.length) (j : Fin P.m) :
    Fn C E (fun x => Chart50.read D f (y x) j) := by
  apply Fn.endpoint (D.θ j) (fun x => env (transport f P.N.r []) (y x) [])
  intro d r k
  match d with
  | 0 => exact hy.2 k
  | 3 => exact Fn.const _ (a.base r k)
  | 1 | 2 | _+4 => exact Fn.zero

theorem divisor (b : B) (hy : Tuple C E y P.N.vs.length) (r : Fin (P.layout.dim b)) :
    Fn C E (fun x => divisors (rows P f) P.layout (Chart50.read D f (y x))
      D.blocks.plan.ref b r) :=
  apply_mat (fun x => P.layout.readD b (Chart50.read D f (y x)))
    (fun _ => P.layout.vector (rows P f) (D.blocks.plan.ref b))
    (fun j k => a.read hy (P.layout.D b j k)) (a.reference b) r

theorem forward (b : B) (hy : Tuple C E y P.N.vs.length)
    (r : Fin (P.layout.dim b)) (j : Fin (width (.play s l) deg)) :
    Fn C E (fun x => Chart50.forward D f b (y x) r j) :=
  (a.divisor b hy r).inv.mul (a.read hy (P.layout.D b r j))

theorem inverse (b : B) (hy : Tuple C E y P.N.vs.length)
    (j : Fin (width (.play s l) deg)) (r : Fin (P.layout.dim b)) :
    Fn C E (fun x => Chart50.inverse D f b (y x) j r) :=
  (a.read hy (P.layout.B b j r)).mul (a.divisor b hy r)

theorem coords (b : B) (hy : Tuple C E y P.N.vs.length)
    (hz : ∀ k, Fn C E (fun x => z x k)) (r : Fin (P.layout.dim b)) :
    Fn C E (fun x => applyMat (Chart50.forward D f b (y x)) (Chart50.raw D f i (z x)) r) :=
  apply_mat (fun x => Chart50.forward D f b (y x)) (fun x => Chart50.raw D f i (z x))
    (a.forward b hy) (a.raw hz) r

theorem change (b : B) (hy : Tuple C E y P.N.vs.length) (hy' : Tuple C E y' P.N.vs.length)
    (r s : Fin (P.layout.dim b)) :
    Fn C E (fun x => EH26.Frame.compose (Chart50.forward D f b (y' x))
      (Chart50.inverse D f b (y x)) r s) :=
  compose_mat (fun x => Chart50.forward D f b (y' x)) (fun x => Chart50.inverse D f b (y x))
    (a.forward b hy') (a.inverse b hy) r s

theorem poly (hy : Tuple C E y P.N.vs.length)
    (p : Env (Coeff50.Entry P.layout) × Term) :
    Fn C E (fun x => readPoly D f (y x) p) := by
  apply term p.2 (fun x => Coeff50.entries D.blocks.plan.ref p.1 (transport f P.N.r [])
    (Chart50.read D f (y x)))
  intro d r k
  let t := p.1 d r k
  exact a.inverse t.b hy t.i t.j

end Data

end EH26.Frame.Matrix51
