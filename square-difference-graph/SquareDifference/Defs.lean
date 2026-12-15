module

public import Mathlib

@[expose] public section

/-!
# The square-difference graph: definition

The definition of `Challenge.lean`, verbatim; the theorem is proved in `SquareDifference.Main`.
-/

namespace Alweiss

/-- The square-difference graph on `ℤ`: `x` and `y` are adjacent when `|x - y| = d ^ 2` for some
integer `d ≠ 0`, that is, when `y = x + d ^ 2` or `x = y + d ^ 2`. -/
def squareGraph : SimpleGraph ℤ where
  Adj x y := ∃ d : ℤ, d ≠ 0 ∧ |x - y| = d ^ 2
  symm := ⟨fun x y ⟨d, hd, h⟩ => ⟨d, hd, by rw [abs_sub_comm]; exact h⟩⟩
  loopless := ⟨fun x ⟨d, hd, h⟩ => by
    simp only [sub_self, abs_zero] at h
    exact hd ((pow_eq_zero_iff two_ne_zero).1 h.symm)⟩

end Alweiss
