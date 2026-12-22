module

public import EH26.Report68

/-! Scalar dominance checks for all selected sites of a physical chart.
The same comparisons serve the full report and subreports without marks. -/

@[expose] public section
namespace EH26.Frame.Race68
open Search57 Valued.Indexed Valued.Indexed.Flat
open Std Lean.Grind Linear Trajectory Cert50 Pass62 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum Truth67
set_option maxHeartbeats 1500000
variable {A B : Type} [DecidableEq B] {k d a n : Nat}
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Menu B a) (cs : Fin n → B)

def cols (is : List (Fin n)) :=
  u.common.map (column l (n:=n) []) ++
  is.flatMap fun i => (Truth67.slots u (some (cs i))).map (column l [i])

def holds (ts : List (List Term)) :=
  ∀ ts' ∈ ts, below (ts'.map (Term.eval (ops R) (envM x)))

end EH26.Frame.Race68
