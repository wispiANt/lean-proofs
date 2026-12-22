module

public import EH26.Search57Menu

/-! Relabeling guard tests commutes with scalar elimination, even through
the duplication of bodies and index shifts in projection. -/

@[expose] public section
namespace EH26.Frame.Search58
open Valued.Indexed Search57
variable {C : Type}

abbrev Raw (C : Type) := Source Unit (Guard C)

def forget : Raw C → Rank54.Program C
  | .literal b => .literal b
  | .guard g is => .guard g.meaning is
  | .atom k is q => .atom k is q
  | .neg p => .neg (forget p)
  | .both p q => .both (forget p) (forget q)
  | .block k p => .block k (forget p)
  | .scalar k p => .scalar k (forget p)

def strip : Body Unit (Guard C) → Body Unit (List (Nat × C) → Prop)
  | .literal b => .literal b
  | .guard g is => .guard g.meaning is
  | .atom k is q => .atom k is q
  | .neg p => .neg (strip p)
  | .both p q => .both (strip p) (strip q)
  | .block k p => .block k (strip p)

theorem strip_project (d : Depth) (k : Valued.Kind) (p : Body Unit (Guard C)) :
    strip (project () d k p) = project () d k (strip p) := by
  have e : names k (strip p) = names k p := by
    induction p <;> simp_all only [strip,names]
  have rep (s : Name Unit) (l : Nat) :
      strip (replace d k s l p) = replace d k s l (strip p) := by
    clear e
    induction p generalizing l <;> simp_all only [strip,replace]
  unfold project Index.any
  rw [e]
  generalize full () :: names k p = xs
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.foldr_cons,strip,ih]; simp only [choose,strip,rep]

theorem compile_eq (p : Raw C) : erase (p.compile ()) = (forget p).compile () := by
  have enc (q : Body Unit (Guard C)) : erase (encode q) = encode (strip q) := by
    induction q <;> simp_all only [erase,encode,strip]
  have elim (d : Depth) : strip (p.eliminate () d) = (forget p).eliminate () d := by
    induction p generalizing d <;>
      simp_all only [Source.eliminate,strip,forget,strip_project]
  rw [Source.compile,Source.compile,enc,elim]

end EH26.Frame.Search58
