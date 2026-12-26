module

public import MCycles.Six.Gap
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Nearly doubly regular tournaments of orders 9 and 13

`R(2, 3, 4, 8)` (arXiv:2403.07629, p. 13): the vertices are the residues modulo 9, and `i → j` when
`j - i ∈ {2, 3, 4, 8}`. `R(1, 2, 3, 5, 6, 9)` modulo 13 was found by a search. The checks of the
matrices are finite computations by the Lean kernel.
-/

namespace SixGap
open Finset Matrix

/-- The rotational tournament `R(2, 3, 4, 8)` of order 9. -/
def rotNine : Tournament (Fin 9) where
  arc i j := j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 8
  irrefl := by decide
  oneArc := by decide

/-- Its sign matrix, as a function that can be evaluated. -/
def rotNineSign (i j : Fin 9) : ℤ :=
  if j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 8 then 1
  else if i - j = 2 ∨ i - j = 3 ∨ i - j = 4 ∨ i - j = 8 then -1 else 0

theorem sgn_rotNine (i j : Fin 9) : sgn rotNine i j = (rotNineSign i j : ℚ) := by
  simp only [sgn, rotNineSign, rotNine]
  push_cast; congr

theorem rotNine_nearlyDoublyRegular : rotNine.NearlyDoublyRegular := by
  rw [nearlyDoublyRegular_iff, regular_iff]
  constructor
  · have : ∀ i, ∑ j, rotNineSign i j = 0 := by decide +kernel
    intro i
    simp only [rs, sgn_rotNine]
    exact_mod_cast this i
  · have : ∀ i j, i ≠ j → (∑ k, rotNineSign i k * rotNineSign j k + 1) ^ 2 = 4 := by
      decide +kernel
    intro i j h
    simp only [(sgn_isSkew _).M_eq, sgn_rotNine]
    exact_mod_cast this i j h

/-- The rotational tournament `R(1, 2, 3, 5, 6, 9)` of order 13. -/
def rotThirteen : Tournament (Fin 13) where
  arc i j := j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 5 ∨ j - i = 6 ∨ j - i = 9
  irrefl := by decide
  oneArc := by decide

/-- Its sign matrix, as a function that can be evaluated. -/
def rotThirteenSign (i j : Fin 13) : ℤ :=
  if j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 5 ∨ j - i = 6 ∨ j - i = 9 then 1
  else if i - j = 1 ∨ i - j = 2 ∨ i - j = 3 ∨ i - j = 5 ∨ i - j = 6 ∨ i - j = 9 then -1 else 0

theorem sgn_rotThirteen (i j : Fin 13) : sgn rotThirteen i j = (rotThirteenSign i j : ℚ) := by
  simp only [sgn, rotThirteenSign, rotThirteen]
  push_cast; congr

theorem rotThirteen_nearlyDoublyRegular : rotThirteen.NearlyDoublyRegular := by
  rw [nearlyDoublyRegular_iff, regular_iff]
  constructor
  · have : ∀ i, ∑ j, rotThirteenSign i j = 0 := by decide +kernel
    intro i
    simp only [rs, sgn_rotThirteen]
    exact_mod_cast this i
  · have : ∀ i j, i ≠ j → (∑ k, rotThirteenSign i k * rotThirteenSign j k + 1) ^ 2 = 4 := by
      decide +kernel
    intro i j h
    simp only [(sgn_isSkew _).M_eq, sgn_rotThirteen]
    exact_mod_cast this i j h

end SixGap
