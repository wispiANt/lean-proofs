module

public import EH26.MinimalSubst

/-! No target is lost under substitution. The converse works at any
interpretation of the reduced program, with arbitrary new parameters. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F]

def Meets (r : World C F) (vs : List F) :=
  ∀ is, Increasing is → ∀ p ∈ r.goals (is.map r.color), p.holds (ops F) (env r vs is)

def restrict (r : World C F) (t : List Bool) : World C F :=
  {r with color := r.color ∘ copy t, X := r.X ∘ copy t, Z := r.Z ∘ copy t}

omit [LT F] in
theorem restrict_env (r : World C F) (t : List Bool) (vs : List F) (is : List Index) :
    env (restrict r t) vs is = env r vs (is.map (copy t)) := by
  funext l i j
  match l with
  | 1 => exact (copy_rows t is r.X i j).symm
  | 2 => exact (copy_rows t is r.Z i j).symm
  | 0 | 3 | _+4 => rfl

end EH26.Frame.Min47
