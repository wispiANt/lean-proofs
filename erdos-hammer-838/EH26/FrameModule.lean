module

public import Std

/-! Upgrade an additive commutative group to the Std integer module
interface using only repeated addition. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std AddCommMonoid AddCommGroup

namespace Repeat
variable {G : Type} [AddCommGroup G]

def nat : Nat → G → G
  | 0, _ => 0
  | n+1, a => nat n a + a

def int : Int → G → G
  | .ofNat k, a => nat k a
  | .negSucc k, a => -(nat (k+1) a)

theorem succ (m : Int) (a : G) : int (m+1) a = int m a + a := by
  cases m with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change 0 = -(0 + a) + a
      rw [zero_add,neg_add_cancel]
    | succ k =>
      change -(nat (k+1) a) = -(nat (k+1) a + a) + a
      rw [neg_add,add_assoc,neg_add_cancel,add_zero]

theorem pred (m : Int) (a : G) : int (m-1) a = int m a + -a := by
  have h := succ (m-1) a
  rw [show m-1+1 = m by omega] at h
  rw [h,add_assoc,add_neg_cancel,add_zero]

theorem sum (m n : Int) (a : G) : int (m+n) a = int m a + int n a := by
  cases n with
  | ofNat k =>
    induction k with
    | zero => change int (m+0) a = int m a + 0; rw [Int.add_zero,add_zero]
    | succ k ih =>
      rw [show Int.ofNat (k+1) = Int.ofNat k + 1 by rfl,← Int.add_assoc,succ,succ,ih,add_assoc]
  | negSucc k =>
    induction k with
    | zero =>
      change int (m-1) a = int m a + -(0+a)
      rw [zero_add,pred]
    | succ k ih =>
      rw [show Int.negSucc (k+1) = Int.negSucc k - 1 by omega,
        ← Int.add_sub_assoc,pred,pred,ih,add_assoc]

@[reducible] def asModule (G : Type) [AddCommGroup G] : IntModule G where
  toAddCommGroup := inferInstance
  nsmul := ⟨nat⟩
  zsmul := ⟨int⟩
  zero_zsmul _ := rfl
  one_zsmul _ := zero_add _
  add_zsmul := sum
  zsmul_natCast_eq_nsmul _ _ := rfl

end Repeat
end EH26.Frame
