module

public import EH26.UniEnum

/-! Returning verified algebraic tuples, one coordinate at a time.
Search termination uses algebraic existence. The runtime search is
independent of the Cauchy model. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R

variable {k d : Nat}

abbrev Coord (k d : Nat) := Fin k × Fin d

def coordinates (k d : Nat) : List (Coord k d) :=
  (List.finRange k).flatMap fun i => (List.finRange d).map fun j => (i,j)

end EH26.Sweep.Scalar.Field.Uni.R
