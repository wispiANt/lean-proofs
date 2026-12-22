module

public import EH26.Seed48

/-! A successful table retains only a factor
of two in its pair tests. Interpolating in the same color amplifies
this to every integer, without requiring determinant samples. -/

@[expose] public section
namespace EH26.Frame.Seed48
open Std Lean.Grind Trajectory Gap45
variable {F I C : Type} [Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [LT I]

omit [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
private theorem scale (n : Nat) (a b : F) : (n • a) * b = n • (a * b) := by
  induction n with
  | zero => simp only [NatModule.zero_nsmul,Semiring.zero_mul]
  | succ n ih => rw [NatModule.add_one_nsmul,(show ∀ x y z : F, (x+y)*z = x*z+y*z by intros; grind),ih,NatModule.add_one_nsmul]

theorem amplify (denseI : Dense I) (u v : I → F)
    (pu : ∀ x, 0 < u x) (pv : ∀ x, 0 < v x)
    (twice : ∀ x y, x < y → u y * v x + u y * v x < u x * v y)
    (x y : I) (xy : x < y) : Tiny (u y * v x) (u x * v y) := by
  intro n
  induction n generalizing y with
  | zero =>
    rw [NatModule.zero_nsmul]
    exact OrderedRing.mul_pos (pu _) (pv _)
  | succ n ih =>
    obtain ⟨z,xz,zy⟩ := denseI x y xy
    have a := ih z xz
    have b := twice x z xz
    have c := twice z y zy
    have p := OrderedRing.mul_pos (pu z) (pv x)
    have h : (n+1) • (u z * v x) < u x * v z + u x * v z := by
      rw [NatModule.add_one_nsmul]
      grind
    have q := OrderedRing.mul_lt_mul_of_pos_right h (pu y)
    have r := OrderedRing.mul_lt_mul_of_pos_right c (pu x)
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (pu z)).mp
    rw [scale] at q ⊢
    have e : u y * v x * u z = u z * v x * u y := by grind
    rw [e]
    exact Preorder.lt_trans q (by grind)

end EH26.Frame.Seed48
