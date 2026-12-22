module

public import EH26.Distribute52

/-! Distribute a term simultaneously over a family of fields,
so all instances use the same words and integer coefficients. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Model56
open Std Lean.Grind Trajectory Place49 Lead52
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {X : Type 1} {F : X → Type} [∀ x, Lean.Grind.Field (F x)] [∀ x, LT (F x)]
  {A : Type} {n : Nat} (s : Schedule A) (u : (x : X) → Fin n → Tape (F x))
  (typed : ∀ x r, Typed s (u x r))

def observe (t : Term) (x : X) := t.eval (ops (F x)) (read (List.ofFn (u x)))

end EH26.Frame.Model56
