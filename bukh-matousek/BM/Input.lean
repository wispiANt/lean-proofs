module

public import BM.Statement
public import BM.Ramsey
public import EH26.UniReal

@[expose] public section

/-! Integer polynomial atoms after clearing positive denominators separately in
each rational comparison. Indices are bounded by arity and dimension. -/
namespace BM
open EH26.Sweep.Scalar Field.Uni
abbrev Point (d : Nat) := Vec R d

variable {d k : Nat}

noncomputable def Poly.eval (xs : List (Point d)) : Poly k d → R
  | .int a => (ops R).int a
  | .coord i j => (xs[i.val]?.getD (fun _ => (ops R).int 0)) j
  | .add p q => (ops R).add (p.eval xs) (q.eval xs)
  | .mul p q => (ops R).mul (p.eval xs) (q.eval xs)

def Formula.eval (xs : List (Point d)) : Formula k d → Prop
  | .eq p q => p.eval xs = q.eval xs
  | .lt p q => p.eval xs < q.eval xs
  | .neg p => ¬ p.eval xs
  | .both p q => p.eval xs ∧ q.eval xs

def Predicate.holds (p : Predicate d) (xs : List (Point d)) := p.body.eval xs

def Input.isES (a : Input) := ES Predicate.arity Predicate.holds a.family
def Input.feasible (a : Input) := Sweep Predicate.arity Predicate.holds a.family

theorem Input.failure (a : Input) : ¬ a.isES ↔ ∀ m, a.feasible m :=
  failure_iff _ _ _

end BM
