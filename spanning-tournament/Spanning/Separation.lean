module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
variable {n : Nat}

/-- All surviving cross arcs point from the source side to the sink side. -/
def Sep (T : Digraph n) (s : List (Fin n)) (X : Fin n → Prop) : Prop :=
  ∀ a b, a ∉ s → b ∉ s → X a → ¬ X b → T a b

end Spanning
