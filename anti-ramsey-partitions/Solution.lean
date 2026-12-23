module

public import ArStar

@[expose] public section

/-! # Final statements. `Challenge.lean` has the same statements with their definitions. -/

namespace ArStar

/-- **Question 6.1.** The answer is yes, for every `r ≥ 5`. -/
theorem question_six_one (r : ℕ) (hr : 5 ≤ r) :
    arStar r ≤ (r - 1).choose ⌈(r : ℚ) / 2⌉₊ + cZ ⌈(r : ℚ) / 2⌉₊ := by
  rw [ceil_half]; exact arStar_le hr

/-- **Theorem 4.3** of the paper, the reverse inequality. -/
theorem theorem_four_three (r : ℕ) (hr : 1 ≤ r) :
    (r - 1).choose ⌈(r : ℚ) / 2⌉₊ + cZ ⌈(r : ℚ) / 2⌉₊ ≤ arStar r := by
  rw [ceil_half]; exact arStar_ge hr

/-- The exact value of `ar*(r)` for `r ≥ 5`. -/
theorem arStar_eq (r : ℕ) (hr : 5 ≤ r) :
    arStar r = (r - 1).choose ⌈(r : ℚ) / 2⌉₊ + cZ ⌈(r : ℚ) / 2⌉₊ := le_antisymm (question_six_one r hr) (theorem_four_three r (by omega))

end ArStar
