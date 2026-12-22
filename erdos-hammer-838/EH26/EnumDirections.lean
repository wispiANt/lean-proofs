module

public import EH26.EnumVector

/-! Executable flag operations for an isolated algebraic direction.
The decision procedures operate on integer sign queries throughout. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open EH26.Sweep.Flags
variable {n : Nat} {i : Isolator} {x : R}

theorem sign_mul_pos (a : R) {b : R} (h : 0 < b) : sign (a*b) = sign a := by
  apply P.sign_eq
  rw [sg_mul,sg_pos h,Int.mul_one]

abbrev Generator.dim (g : Generator) := short g.iso

end EH26.Sweep.Scalar.Field.Uni.R.Enum
