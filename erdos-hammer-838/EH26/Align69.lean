module

public import EH26.Pass69
public import EH26.Pivot69

/-! The previous sign check pairs precisely the nonzero observations on
both sides of each legal pivot. The shape check pairs the remaining slots. -/

@[expose] public section
namespace EH26.Frame.Align69
open Std Trajectory Cert50 Test69 Pivot69
open EH25.SweepOnline (orient orient_map)
variable {A B : Type} [DecidableEq A] [DecidableEq B] {a : Nat}
  (z : Round A B)

omit [DecidableEq B] in
theorem get_inj (xs : List B) (nd : xs.Nodup) (i j : Fin xs.length)
    (eq : xs.get i = xs.get j) : i = j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rcases List.nodup_cons.mp nd with ⟨out,nd⟩
    rcases i with ⟨_|i,hi⟩ <;> rcases j with ⟨_|j,hj⟩
    · rfl
    · change x = xs.get ⟨j,Nat.lt_of_succ_lt_succ hj⟩ at eq
      exact False.elim (out (eq.symm ▸ xs.get_mem ⟨j,Nat.lt_of_succ_lt_succ hj⟩))
    · change xs.get ⟨i,Nat.lt_of_succ_lt_succ hi⟩ = x at eq
      exact False.elim (out (eq ▸ xs.get_mem ⟨i,Nat.lt_of_succ_lt_succ hi⟩))
    · exact Fin.ext (congrArg Nat.succ (congrArg Fin.val
        (ih nd ⟨i,Nat.lt_of_succ_lt_succ hi⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ eq)))

omit [DecidableEq A] in
theorem right (nd : z.new.Nodup) (i : Fin z.new.length) :
    code z (decode z i) = i :=
  get_inj z.new nd _ _ (inverse z _)

end EH26.Frame.Align69
