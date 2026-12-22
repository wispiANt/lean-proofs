module

public import EH26.FrameLift
public import EH26.FrameNatural
public import EH26.UniReal

/-! Polynomial IVT gives divisibility of the actual natural group. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Natural
open Lean.Grind Std EH26.Sweep.Scalar.Field.Uni
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

def power : Nat → P F
  | 0 => P.C 1
  | n+1 => power n * P.X

theorem power_positive (n : Nat) {x : F} (p : 0 < x) : 0 < power n x := by
  induction n with
  | zero => exact OrderedRing.zero_lt_one
  | succ n ih => exact OrderedRing.mul_pos ih p

theorem power_large (n : Nat) {x : F} (p : 1 ≤ x) : 1 ≤ power n x := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    have pos : 0 ≤ x := le_trans (Preorder.le_of_lt OrderedRing.zero_lt_one) p
    have k := OrderedRing.mul_le_mul_of_nonneg_right ih pos
    rw [Semiring.one_mul] at k
    exact le_trans p k

theorem roots (iv : P.IVT F) (n : Nat) {x : F} (p : 0 < x) :
    ∃ y, 0 < y ∧ power (n+1) y = x := by
  have one := OrderedRing.zero_lt_one (R:=F)
  have pos : 0 < x+1 := by grind
  let q : P F := power (n+1) + P.C (-x)
  have a : q 0 < 0 := by
    change power n (0:F) * 0 + -x < 0
    grind
  have b : 0 < q (x+1) := by
    have k := OrderedRing.mul_le_mul_of_nonneg_right
      (power_large n (show 1 ≤ x+1 by grind)) (Preorder.le_of_lt pos)
    change 0 < power n (x+1) * (x+1) + -x
    grind
  obtain ⟨y,hy,_,e⟩ := iv q 0 (x+1) pos (OrderedRing.mul_neg_of_neg_of_pos a b)
  change power (n+1) y + -x = 0 at e
  exact ⟨y,hy,by grind⟩

theorem power_val (n : Nat) {x : F} (p : 0 < x) : val (power n x) = n • val x := by
  induction n with
  | zero =>
    rw [NatModule.zero_nsmul]
    exact (value F).one
  | succ n ih =>
    change val (power n x * x) = _
    rw [pos_mul (power_positive n p) p,ih,NatModule.add_one_nsmul]

theorem divisible (iv : P.IVT F) : Linear.Divisible (Group F) := by
  intro n g
  obtain ⟨x,hx,rfl⟩ := onto g
  obtain ⟨y,hy,h⟩ := roots iv n hx
  exact ⟨val y,by rw [← power_val _ hy,h]⟩

end EH26.Frame.Natural
