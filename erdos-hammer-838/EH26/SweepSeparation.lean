module

public import EH26.SweepAlign

/-! Derive the scalar sign and ratio separation laws from a decidable
ordered field and density of the rational image. -/

@[expose] public section
namespace EH26.Sweep.Flags
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
    [OrderedRing K] [DecidableEq K] [DecidableLT K]

def sgn (x : K) : Option Bool :=
  if x = 0 then none else some (decide (0 < x))

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
@[simp] theorem sgn_zero (x : K) : sgn x = none ↔ x = 0 := by
  simp [sgn]

theorem sgn_pos {x : K} (h : 0 < x) : sgn x = some true := by
  have ne : x ≠ 0 := by grind
  simp [sgn,ne,h]

theorem sgn_neg {x : K} (h : x < 0) : sgn x = some false := by
  have ne : x ≠ 0 := by grind
  have np : ¬0 < x := by grind
  simp [sgn,ne,np]

theorem sgn_cases {a b : K} (ha : sgn a ≠ none) (eq : sgn a = sgn b) :
    (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  unfold sgn at ha eq
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableEq K] [DecidableLT K] in
theorem ratio_mul (x a : K) (ha : a ≠ 0) : x / a * a = x := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel ha,Semiring.mul_one]

theorem preserve {a b x y : K} (ha : sgn a ≠ none) (eq : sgn a = sgn b)
    (cross : x*b = y*a) : sgn x = sgn y := by
  have nz := mt (sgn_zero a).mpr ha
  let c := x/a
  have xa : c*a = x := ratio_mul _ _ nz
  have yb : c*b = y := by
    have h : (c*b)*a = y*a := by
      rw [Semiring.mul_assoc,CommSemiring.mul_comm b a,← Semiring.mul_assoc,xa,cross]
    rw [← ratio_mul (c*b) a nz,← ratio_mul y a nz]
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind
  rw [← xa,← yb]
  rcases LinearOrder.trichotomy 0 c with cp | cz | cn
  · rcases sgn_cases ha eq with ⟨ap,bp⟩ | ⟨an,bn⟩
    · rw [sgn_pos (OrderedRing.mul_pos cp ap),sgn_pos (OrderedRing.mul_pos cp bp)]
    · rw [sgn_neg (OrderedRing.mul_neg_of_pos_of_neg cp an),
        sgn_neg (OrderedRing.mul_neg_of_pos_of_neg cp bn)]
  · rw [← cz,Semiring.zero_mul,Semiring.zero_mul]
  · rcases sgn_cases ha eq with ⟨ap,bp⟩ | ⟨an,bn⟩
    · rw [sgn_neg (OrderedRing.mul_neg_of_neg_of_pos cn ap),
        sgn_neg (OrderedRing.mul_neg_of_neg_of_pos cn bp)]
    · rw [sgn_pos (OrderedRing.mul_pos_of_neg_of_neg cn an),
        sgn_pos (OrderedRing.mul_pos_of_neg_of_neg cn bn)]

def Opp (x y : K) := sgn x ≠ none ∧ sgn y ≠ none ∧ sgn x ≠ sgn y

theorem opposite {a b x y r : K} (ha : sgn a ≠ none) (eq : sgn a = sgn b)
    (left : -(x/a) < r) (right : r < -(y/b)) : Opp (x+r*a) (y+r*b) := by
  have nz := mt (sgn_zero a).mpr ha
  have nz' := mt (sgn_zero b).mpr (show sgn b ≠ none from fun h => ha (eq.trans h))
  have u : 0 < x/a+r := by grind
  have v : y/b+r < 0 := by grind
  have l : x+r*a = (x/a+r)*a := by have := ratio_mul x a nz; grind
  have h : y+r*b = (y/b+r)*b := by have := ratio_mul y b nz'; grind
  rw [l,h]
  rcases sgn_cases ha eq with ⟨ap,bp⟩ | ⟨an,bn⟩
  · unfold Opp
    rw [sgn_pos (OrderedRing.mul_pos u ap),sgn_neg (OrderedRing.mul_neg_of_neg_of_pos v bp)]
    decide
  · unfold Opp
    rw [sgn_neg (OrderedRing.mul_neg_of_pos_of_neg u an),sgn_pos (OrderedRing.mul_pos_of_neg_of_neg v bn)]
    decide

theorem separate (cast : Rat → K) (dense : ∀ x y, x < y → ∃ r, x < cast r ∧ cast r < y)
    {a b x y : K} (ha : sgn a ≠ none) (eq : sgn a = sgn b) (ne : x*b ≠ y*a) :
    ∃ r, Opp (x+cast r*a) (y+cast r*b) := by
  rcases LinearOrder.trichotomy (-(x/a)) (-(y/b)) with lt | e | gt
  · obtain ⟨r,l,h⟩ := dense _ _ lt
    exact ⟨r,opposite ha eq l h⟩
  · have same : x/a = y/b := by grind
    have nz := mt (sgn_zero a).mpr ha
    have nz' := mt (sgn_zero b).mpr (show sgn b ≠ none from fun h => ha (eq.trans h))
    apply False.elim
    apply ne
    rw [← ratio_mul x a nz,← ratio_mul y b nz',same]
    grind
  · obtain ⟨r,l,h⟩ := dense _ _ gt
    obtain ⟨p,q,ne⟩ := opposite (fun h => ha (eq.trans h)) eq.symm l h
    exact ⟨r,q,p,Ne.symm ne⟩

end EH26.Sweep.Flags
