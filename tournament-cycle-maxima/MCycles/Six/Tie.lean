module

public import MCycles.Six.Regular
public import MCycles.Six.Integral

@[expose] public section

/-!
# A second extremal tournament of order 7

Reverse the cyclic triangle `0 → 1 → 3 → 0` in the quadratic residue tournament of order 7. The
result has 35 cycles of length 6, as many as the doubly regular tournament, and is not doubly
regular. So the characterisation of equality starts at order 8.
-/

namespace SixGap
open Finset Matrix

/-- The sign matrix. -/
def tieA : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, -1, 1, 1, 1, -1, -1;
     1, 0, 1, -1, -1, 1, -1;
     -1, -1, 0, 1, 1, -1, 1;
     -1, 1, -1, 0, 1, 1, -1;
     -1, 1, -1, -1, 0, 1, 1;
     1, -1, 1, -1, -1, 0, 1;
     1, 1, -1, 1, -1, -1, 0]

/-- The same entries as a plain function, for `decide`. -/
def tieE (i j : Fin 7) : ℤ := tieA i j

def tie7 : Tournament (Fin 7) where
  arc i j := tieA i j = 1
  irrefl := by decide +kernel
  oneArc v w := by
    have a : ∀ v w : Fin 7, v = w ∨ (tieE v w = 1 ∧ tieE w v = -1) ∨
        (tieE v w = -1 ∧ tieE w v = 1) := by decide +kernel
    intro h
    rcases a v w with x | ⟨x, y⟩ | ⟨x, y⟩
    · exact absurd x h
    all_goals
      change tieE v w = 1 ↔ ¬ tieE w v = 1
      simp [x, y]

theorem tie7_sign : tie7.signMatrix = tieA := by
  ext i j
  have a : ∀ i j : Fin 7, (tieE i j = 1 ∧ tieE j i = -1) ∨ (tieE i j = -1 ∧ tieE j i = 1) ∨
      (tieE i j = 0 ∧ tieE j i = 0) := by decide +kernel
  have r : ∀ i j, tie7.arc i j ↔ tieE i j = 1 := fun _ _ => Iff.rfl
  change _ = tieE i j
  simp only [Tournament.signMatrix, r]
  rcases a i j with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> simp [x, y]

theorem tie7_count : tie7.cycleCount 6 = 35 := by
  have e := six_identity tie7 7 (by simp)
  simp only [Tournament.excess, Tournament.gram, tie7_sign] at e
  have f : ((7 : ℤ) ^ 6 - 9 * 7 ^ 5 + 21 * 7 ^ 4 - 22 * 7 ^ 3 + 9 * 7
        - (6 * 7 ^ 3 - 48 * 7 ^ 2 + 84 * 7 - 66) * ∑ i, (∑ w, tieA i w) ^ 2
        + 21 * ((tieA * tieA.transpose) ^ 2).trace
        - 3 * ∑ i, (∑ w, tieA i w) ^ 4
        + 12 * ∑ i, (∑ w, tieA i w) ^ 2 * ∑ j, tieA i j * (∑ w, tieA j w)
        + (6 * 7 - 42) * ∑ i, (∑ j, tieA i j * (∑ w, tieA j w)) ^ 2
        + 3 * (∑ i, (∑ w, tieA i w) ^ 2) ^ 2
        - ((tieA * tieA.transpose) ^ 3).trace)
      = 384 * 35 := by decide +kernel
  have g := e.trans f
  omega

theorem tie7_not_dr : ¬ tie7.DoublyRegular := by
  classical
  intro h
  have := ((doublyRegular_iff tie7).mp h).2 0 2 (by decide)
  rw [← gram_cast, Tournament.gram, tie7_sign] at this
  have e : (tieA * tieA.transpose) 0 2 = 3 := by decide +kernel
  rw [e] at this; norm_num at this

end SixGap
