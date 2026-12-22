module

public import EH26.Order70

/-! Local observation and truth tables in a homogeneous symbol order.
Rank directly in the ambient sorted list, including for short subwords. -/

@[expose] public section
namespace EH26.Frame.Truth70
open Std Lean.Grind Sweep.Flags Describe60 Truth64 Erdos838.Group
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Truth67 (Expr Key column value spike one observe Menu slots)
open Order70 (keys rankAt)
open scoped Classical
variable {k d a n m : Nat} (o : Sweep.Pivot.OrderTable (Order69.Label a))
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)

noncomputable def eval (N : Nat) (is : List Nat) : Expr a → Formal Nat R
  | .empty => 0
  | .common j v => value l x h (rank (keys o N) (0,j)) v
  | .role i j v => match is[i]? with
    | none => 0
    | some u => value l x h (rank (keys o N) (u+1,j)) v
  | .sum p q => eval N is p + eval N is q

abbrev Valid := OrderChecks (Sweep.Pivot.reader Sweep.Flags.rational o) 3
variable (ok : Valid o)
variable (f : Fin n → Fin m) (inc : ∀ i j, i < j → f i < f j)

theorem restrict (is : List (Fin n)) (p : Expr a) :
    (symbols (basis x l h) (rankAt o f) (keys o n) (Order70.ordered o Sweep.Flags.rational ok f inc)).value (column l is p) =
    eval o l x h m (is.map (fun i => (f i).val)) p := by
  let s := symbols (basis x l h) (rankAt o f) (keys o n) (Order70.ordered o Sweep.Flags.rational ok f inc)
  have z : s.value (zero _ _) = 0 := (s.side []).at_zero
  induction p with
  | empty => exact z
  | common j v =>
    rw [column,eval,one _ _ _ _ _ _ _ ((Order70.mem o _).mpr (Nat.zero_le n)) v]
    simp [rankAt,Order70.embed,Truth67.place]
  | role i j v =>
    rw [column,eval,List.getElem?_map]
    cases is[i]? with
    | none => exact z
    | some u =>
      change s.value (spike l (u.val+1,j) v) = _
      unfold s
      rw [one _ _ _ _ _ _ _ ((Order70.mem o _).mpr u.isLt) v]
      simp [rankAt,Order70.embed,Truth67.place,u.isLt]
  | sum p q ih jh => rw [column,eval,Pivot58.Symbols.sum_eq,ih,jh]

end EH26.Frame.Truth70
