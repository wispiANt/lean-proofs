module

public import EH26.Pivot67

/-! The finite pivot test compares only compatible choices. Incompatible
choices have empty generator lists, so their comparison is automatic. -/

@[expose] public section
namespace EH26.Frame.Pivot67
open Sweep Sweep.Flags Erdos838.Group Symbols61
open scoped Pivot
variable {A r : Nat} {D J L I : Type}
    (legal : Fin A → Fin A → Bool) (m : Pivot57.Menu A r D L I)
    (u : Word A)

theorem column (d : D) (j : Nat → Nat) :
    Pivot.column (mask legal m).table u (.atom (d,1) j) =
    Pivot.column m.table u (.atom (d,1) j) := by
  funext q
  simp only [Pivot.column,coeff,Expr.read,Pivot.weighted,Pivot57.Menu.table]
  rw [show (mask legal m).arity = m.arity from rfl]
  generalize m.arity d = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Expr.part,Expr.part,ih]; rfl

theorem block (xs : List Nat) (ds : List D) :
    (mask legal m).block u xs ds = m.block u xs ds := by
  simp only [Pivot57.Menu.block,column]
  rfl

theorem observations (ok : legal (u.color u.p) u.alt = true) (xs : List Nat) :
    (mask legal m).observations u xs = m.observations u xs := by
  rw [Pivot57.Menu.observations,block,Pivot57.Menu.observations]
  simp only [mask,ok,if_true]

theorem matches_iff (t : Keys J L) (b : Blocks A J I) (n : Nat) :
    Matches legal (mask legal m) t b n ↔ Matches legal m t b n := by
  constructor <;> intro h <;> constructor
  all_goals
    first
    | exact fun u hu ok s xs hx => by simpa only [observations legal m u ok] using h.tests u hu ok s xs hx
    | exact fun u hu ok s => by simpa only [block,show (mask legal m).col (u.color u.p) u.alt = m.col (u.color u.p) u.alt by simp [mask,ok]] using h.here u hu ok s
    | exact fun u hu ok s i hi => by simpa only [Pivot57.Menu.past,block,show (mask legal m).earlier (u.color u.p) u.alt = m.earlier (u.color u.p) u.alt by simp [mask,ok]] using h.past u hu ok s i hi
    | exact fun u hu ok s => by simpa only [block,show (mask legal m).common (u.color u.p) u.alt = m.common (u.color u.p) u.alt by simp [mask,ok]] using h.last u hu ok s

end EH26.Frame.Pivot67
