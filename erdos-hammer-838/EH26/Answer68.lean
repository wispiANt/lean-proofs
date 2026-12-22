module

public import EH26.Chain68Checked
public import EH26.Marks68Check
public import EH26.Race68
public import EH26.Slots68Entries

/-! One expression table for the chain, the pivot comparisons and the
generated truth job. No hypothesis equates these representations. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Answer68
open Linear Std Lean.Grind Trajectory Cert50 Syntax60 Describe60 Pass62 Symbols61
open Sweep Sweep.Flags Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Chain65 (Prescription word)
open scoped Classical
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {A B D : Type} [DecidableEq B] [DecidableEq D] {n k d a c r : Nat}
  (C : Cert A B) (U : Ultra Trials) (hn : 0 < n)
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (P : Prescription A (Formal Nat R))
  (decode : Fin c → B) (code : B → Fin c)
  (rows : Slots68.Rows c a)
  (observations : List (List B × Term × Field.Sign × Truth67.Expr a))
  (m : Pivot57.Menu c r D (Fin a ⊕ Fin a) (Fin l.length))
  (legal : Fin c → Fin c → Bool) (o : Pivot.OrderTable (Fin a ⊕ Fin a))
/-- Keep the physical list order. Project each repeated key to the
traversal coordinate used by Pivot, even on a reverse pass. -/
def keysFor (back : Bool) (a n : Nat) : Keys (Truth67.Key a) (Fin a ⊕ Fin a) :=
  { Slots68.keys a n with
    name := fun p side j => match j.1 with
      | 0 => (side,.inl j.2,p)
      | i+1 => (side,.inr j.2,if i < n then pos back n i else i) }

theorem name_site (back : Bool) (i : Nat) (hi : i < n) (p : Nat) (s : Bool) (j : Fin a) :
    (keysFor back a n).name p s (pos back n i + 1,j) = (s,.inr j,i) := by
  simp [keysFor,Chain68.pos_lt back hi,inv back hi]

end EH26.Frame.Answer68
