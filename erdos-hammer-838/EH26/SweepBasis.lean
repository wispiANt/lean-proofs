module

public import EH26.SweepSeparation

/-! A finite rational basis in a computable ordered field supplies the
coefficient operations used by the flag algorithm. -/

@[expose] public section
namespace EH26.Sweep.Flags
open Lean.Grind Std

variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
    [OrderedRing K] [DecidableEq K] [DecidableLT K]

structure Basis (I K : Type) [Field K] [LT K] where
  indices : Enum I
  cast : Rat → K
  dense : ∀ x y, x < y → ∃ r, x < cast r ∧ cast r < y
  value : Coef I → K
  injective : ∀ x, value x = 0 ↔ ∀ i, x i = 0
  additive : ∀ x y, value (plus x y) = value x + value y
  linear : ∀ r x, value (times r x) = cast r * value x

def Basis.directions (b : Basis I K) : Directions I where
  basis := b.indices
  sign x := sgn (b.value x)
  vanishes x := (sgn_zero _).trans (b.injective x)
  same a c x y := decide (b.value x * b.value c = b.value y * b.value a)
  zero a c := by
    have hz := (b.injective (fun _ => 0)).mpr (fun _ => rfl)
    simp [hz,Semiring.zero_mul]
  additive a c x y z w := by
    simp only [decide_eq_true_eq,b.additive]
    grind
  scale a c x y r := by
    simp only [decide_eq_true_eq,b.linear]
    grind
  preserve _ _ _ _ h e k := preserve h e (of_decide_eq_true k)
  separate a c x y h e k := by
    have ne : b.value x * b.value c ≠ b.value y * b.value a := fun eq => k (decide_eq_true eq)
    obtain ⟨r,hr⟩ := separate b.cast b.dense h e ne
    refine ⟨r,?_⟩
    simpa only [b.additive,b.linear,Opp] using hr

def rationalBasis : Basis Unit Rat where
  indices := ⟨[()],by simp⟩
  cast := id
  dense x y h := by
    refine ⟨(x+y)/2,?_,?_⟩
    · apply (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).mpr
      grind
    · apply (Rat.div_lt_iff (by decide : (0 : Rat) < 2)).mpr
      grind
  value x := x ()
  injective x := ⟨fun h i => by cases i; exact h,fun h => h ()⟩
  additive _ _ := rfl
  linear _ _ := rfl

def rational := rationalBasis.directions

end EH26.Sweep.Flags
