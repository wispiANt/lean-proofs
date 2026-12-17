module

public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

open Polynomial

namespace RangeGap

noncomputable def sharpExample : (ZMod 19)[X] :=
  C 5 + C 17 * X ^ 2 + C 6 * X ^ 4 + C 3 * X ^ 6 + C 14 * X ^ 8 + C 15 * X ^ 10

/-- Equality in the strict branch, even under reflection symmetry. -/
theorem sharp_example :
    (∑ a : ZMod 19, (sharpExample.eval a).val) = 19 ∧
    (∀ a : ZMod 19, sharpExample.eval (-a) = sharpExample.eval a) ∧
    sharpExample.natDegree = 10 := by
  unfold sharpExample
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro a
    ring
  · rw [natDegree_add_eq_right_of_natDegree_lt,
        natDegree_C_mul_X_pow _ _ (by decide)]
    rw [natDegree_C_mul_X_pow _ _ (by decide)]
    refine lt_of_le_of_lt ?_ (show 8 < 10 by decide)
    repeat' refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]
      decide
    all_goals exact (natDegree_C_mul_X_pow_le _ _).trans (by decide)

end RangeGap
