module

public import EH26.JointLimit
public import EH26.JointPrune

/-! The real coefficient and the algorithm for it. An arbitrary Lean
function does not provide an effectivity guarantee for its own code.
A proposed positive stream must be supplied as executable code. -/

@[expose] public section
namespace EH26.Joint
open EH26.Sweep.Scalar.Field.Uni EH26.Tail EH26.Cofinal
open R (rat)

variable (t : Test) (a : Access t)

theorem accurate (h : Lift) (s : Sound t) (k : Nat) :
    rat (estimate t a k) - rat (unitAt k)/2 < coefficient ∧
      coefficient < rat (estimate t a k) + rat (unitAt k)/2 := by
  let b := box t a (unitAt k)
  have q := chain t a h s
  have u := q.encloses _ (unit_pos k)
  have l : rat b.1 ≤ coefficient := coefficient_lower u.1
  have r : coefficient ≤ rat b.2 := coefficient_upper u.2
  have w : b.2 - b.1 < unitAt k := q.width _ (unit_pos k)
  have m := Tail.half (b.1+b.2)
  have j : rat (b.2-b.1) < rat (unitAt k) := (R.lt_rat _ _).mpr w
  have v : rat (mid b)*rat 2 = rat b.1 + rat b.2 := by
    rw [R.mul_rat,R.add_rat]
    exact congrArg rat m
  have d : (rat (unitAt k)/2)*2 = rat (unitAt k) := by
    have e := R.mul_inv (x:=2) (by have := R.pos_one; grind)
    change rat (unitAt k)*(2:R)⁻¹*2 = _
    grind
  rw [← R.sub_rat] at j
  change rat (mid b)*2 = _ at v
  change rat (mid b) - _ < _ ∧ _ < rat (mid b) + _
  grind

end EH26.Joint
