module

public import EH26.Marks68Check
public import EH26.Race68

/-! Dominance is local to the selected roles. Read a short list of columns
at the ranks of any increasing occurrence, and compare it with the columns
at those same positions in the full word. The corresponding scalar signs
agree even though the lists of symbol coefficients need not have equal
lengths. -/

@[expose] public section
namespace EH26.Frame.Race69
open Std Lean.Grind Cert50 Describe60 Pass62 Truth67
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Classical
variable {A B : Type} [DecidableEq B] {k d a n m : Nat}
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Menu B a) (cs : Fin n → B)
  (f : Fin m → Fin n) (inc : ∀ i j, i < j → f i < f j)

variable (C : Syntax60.Cert A B)

/-- Pad only to give the finite lookup a total type. Every enumerated
color vector has the requested length. -/
def atColor (C : Syntax60.Cert A B) (m : Nat) (bs : List B) (i : Fin m) :=
  bs[i.val]?.getD C.l.dummy

def Supported (C : Syntax60.Cert A B) :=
  ∀ bs, bs.length ∉ C.priorTests.map Prod.fst → C.races bs = []

section
variable (s : Trajectory.Schedule A) (z : Trajectory.Round A B)
  (ans : Cert64.Answer) (step : Cert64.Step) (T : Tests)
local notation "P" => Table65.pass s z ans step T

omit [DecidableEq B] in
theorem generated : Supported (P) := by
  intro bs no
  change bs.length ∉ T.map Prod.fst at no
  change (Lead52.termsAt T bs.length).map _ = []
  rw [Marks68.absent T _ no,List.map_nil]

end
end EH26.Frame.Race69
