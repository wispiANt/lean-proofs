module

public import EH26.Answer68
public import EH26.Pivot67Finite
public import EH26.Shape68

/-! Compile a pivot test directly over the menu's own finite types.
This avoids a second, separately serialized table with unrelated labels. -/

@[expose] public section
namespace EH26.Frame.Test69
open Std Trajectory Cert50 Sweep Flags Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
variable {k d c r : Nat} {D L A B : Type} [DecidableEq D] [DecidableEq L]
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (m : Pivot57.Menu c r D L (Fin l.length)) (o : Pivot.OrderTable L)

def fixed (w : Erdos838.Group.Word c) :=
  let ls := Pivot.names Flags.rational o m.labels w.n false
  let rs := Pivot.names Flags.rational o m.labels w.n true
  scan l (ls.length + rs.length) ls rs (Pivot.generators m.table m.cat w r)

omit [DecidableEq L] in
theorem fixed_iff (w : Erdos838.Group.Word c) :
    (fixed l m o w).holds (ops R) (envM x) ↔
    Pivot.fixed m.table m.cat (direction l x h) o r w = true :=
  scan_iff l x h _ _ _ _

def scalar :=
  Sentence.both (.truth (Pivot.valid Flags.rational o m.labels))
    (.all (Pivot.choices c (Erdos838.Group.bound r c)) (fixed l m o))

theorem scalar_iff :
    (scalar l m o).holds (ops R) (envM x) ↔
    Pivot.test m.table m.cat (direction l x h) o r = true := by
  simp only [scalar,Sentence.holds,Sentence.all_iff,fixed_iff l x h,
    Pivot.test,Bool.and_eq_true,List.all_eq_true]
  rfl

variable (z : Round A B)

def code [DecidableEq B] (y : B) : Fin z.new.length :=
  ⟨z.new.idxOf y, List.idxOf_lt_length_iff.mpr (z.allB y)⟩

def decode (j : Fin z.new.length) := z.new.get j

theorem inverse [DecidableEq B] (y : B) : decode z (code z y) = y := by
  have e := Word53.lookup (z.allB y)
  exact Option.some.inj ((List.getElem?_eq_getElem (code z y).isLt).symm.trans e)

def legal [DecidableEq A] := Pivot67.compatible z (decode z)

theorem compatible [DecidableEq A] [DecidableEq B] (u v : B)
    (e : z.prior u = z.prior v) : legal z (code z u) (code z v) = true :=
  Pivot67.compatible_code z (decode z) (code z) (inverse z) u v e

def attach (b : Cert64.Base) (checks : List Sentence) : Cert64.Base :=
  { b with scalar := .both b.scalar (.all checks id) }

theorem checked (b : Cert64.Base) (checks : List Sentence) (x : b.pattern.Data)
    (ok : (attach b checks).pattern.Valid x) :
    b.pattern.Valid x ∧ ∀ q ∈ checks, q.holds (ops R) (envM x) := by
  have e := ok.1
  change (Sentence.both b.scalar (.all checks id)).holds (ops R) (envM x) at e
  rw [Sentence.holds,Sentence.all_iff] at e
  exact ⟨⟨e.1,ok.2⟩,e.2⟩

end EH26.Frame.Test69
