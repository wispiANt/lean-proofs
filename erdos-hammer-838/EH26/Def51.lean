module

public import EH26.Sweep50
public import EH26.ValuedRename

/-! Local definability over a specified set of field parameters.
Free variables occupy even depths and parameters odd depths. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Local51
open Std Trajectory Cells Cell48 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {K X Y : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

structure Params (K : Type) [Lean.Grind.Field K] where
  ok : K → Prop
  zero : ok 0

def push (E : X → Env K) (p : X × K) := Fiber.push p.2 (E p.1)

def Def (A : Params K) (E : X → Env K) (p : X → Prop) : Prop :=
  ∃ (e : Env K) (u : Nat → Group K) (φ : Valued.Formula),
    (∀ d i j, A.ok (e d i j)) ∧
    ∀ x, p x ↔ φ.holds (Natural.value K) (join (E x) e) u

def Fn (A : Params K) (E : X → Env K) (f : X → K) :=
  Def A (push E) (fun x => x.2 = f x.1)

def Tuple (A : Params K) (E : X → Env K) (y : X → List K) (n : Nat) :=
  (∀ x, (y x).length = n) ∧ ∀ j : Nat, Fn A E (fun x => (y x)[j]?.getD 0)

end EH26.Frame.Local51
