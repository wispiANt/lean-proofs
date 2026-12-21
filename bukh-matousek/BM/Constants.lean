module

public import BM.Statement
public import EH26.ValuedField

@[expose] public section

/-! After projecting the shared field tuple, every remaining field term
is evaluated at zero and hence has padded value zero. -/
namespace BM.Joint
open Std Lean.Grind EH26 EH26.Frame EH26.Frame.Linear EH26.Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}
attribute [local instance] Semiring.natCast Lean.Grind.Ring.intCast

theorem positive_int (v : Valuation F G) (n : Nat) :
    1 ≤ ((↑n + 1 : Int) : F) ∧ v.val ((↑n + 1 : Int) : F) = 0 := by
  induction n with
  | zero =>
    rw [show ((↑(0:Nat) + 1 : Int) : F) = 1 from Lean.Grind.Ring.intCast_one]
    exact ⟨by grind,v.one⟩
  | succ n ih =>
    rw [show (↑(n+1) + 1 : Int) = (↑n + 1 : Int) + 1 by omega,
      Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_one]
    have := OrderedRing.zero_lt_one (R := F)
    let a := ((↑n + 1 : Int) : F)
    have lo := v.mono (x := a) (y := a + 1) (by unfold a; grind) (by grind)
    have hi := v.mono (x := a + 1) (y := a + a) (by unfold a; grind) (by unfold a; grind)
    rw [v.twice] at hi
    unfold a at lo hi
    grind

theorem integer_value (v : Valuation F G) (n : Int) : value v (n : F) = 0 := by
  unfold value
  split
  · rfl
  next nz =>
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact False.elim (nz Lean.Grind.Ring.intCast_zero)
      | succ n => exact (positive_int v n).2
    | negSucc n =>
      change v.val ((-(↑n+1) : Int) : F) = 0
      rw [Lean.Grind.Ring.intCast_neg,v.neg]
      exact (positive_int v n).2

end BM.Joint
