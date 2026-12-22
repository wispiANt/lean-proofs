module

public import Std
public import EH25.OptEval

/-!
The clipped 4/K stopping rule with executable joint enumeration, numerical
evaluation and precision choices. The geometric inputs refer to all rational
assignments and arbitrarily fine series approximants. They need never refer
to the numerical mesh, the enumerator, or the error budget.
-/

@[expose] public section
namespace EH25.Opt
open Erdos838 Erdos838.Core

structure Catalog (α : Type) where
  all : Nat → List α
  menu : α → Menu
  bound : Nat → Rat

variable {α : Type} {marked : α → Prop}

namespace Catalog
variable (c : Catalog α)

def sample (a : α) (p : Point) (n : Nat) := (c.menu a).d.sample (atom n) p

end Catalog
end EH25.Opt
