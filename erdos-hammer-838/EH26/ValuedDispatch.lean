module

public import EH26.FrameProject
public import EH26.ValuedProfile

/-! A local clause is presented by field lookups, a mixed formula,
and signed observation and value data on the template. Matching its
joint row type suffices even when the actual group is different. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Menu
variable {M X : Type} [IntModule M] [LT M]

structure Clause (M : Type) where
  body : Formula
  signs : Term → Sign
  polynomials : List M
  parameters : List M

namespace Clause

def Accepted (q : Clause M) :=
  run q.signs (answers (q.polynomials ++ q.parameters)) q.body.menu = true

/-- Coordinate maps certify the placement of symbolic polynomial
values and parameters in the larger tuple on *both* sides. -/
structure Presents (q : Clause M) (v : Valuation F G) (base : List M) (xs : X → List G)
    (P : X → Prop) where
  env : X → Env F
  args : X → List G
  reflects : ∀ x, q.body.holds v (env x) (coordinate (args x)) → P x
  signs : ∀ x t, t ∈ q.body.observations → Menu.signs (env x) t = q.signs t
  place : ∀ x, Project (xs x) base
    (obs v (env x) q.body.observations ++ args x) (q.polynomials ++ q.parameters)

def Checked (v : Valuation F G) (base : List M) (xs : X → List G) (P : X → Prop) :=
  ∃ q : Clause M, q.Accepted ∧ Nonempty (q.Presents v base xs P)

theorem Checked.get {base : List M} {xs : X → List G} {P : X → Prop}
    (t : Checked v base xs P) (h : Laws v) (x : X) (k : cone (xs x) = cone base) : P x := by
  obtain ⟨q,a,⟨r⟩⟩ := t
  apply r.reflects
  exact (q.body.table_iff h _ _ q.signs (answers (q.polynomials ++ q.parameters))
    (r.signs x) (fun p _ => congrFun (answers_eq ((r.place x).same k)) p)).mp a

end Clause
end EH26.Valued
