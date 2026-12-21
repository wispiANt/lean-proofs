module

public import DebSokal.Recurrence.Triangular

/-!
# Weights of the reversed recurrence

At order `s + 1`, the first coefficient of the reversed row is multiplied by `1 + s * (n +
1)` at step `n`. This weight is positive for nonnegative `s`.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Peel
open Triangles

variable {s : ℝ}

def weight (s : ℝ) (n : ℕ) := s*(n+1 : ℝ)+1
lemma weight_pos (hs : 0 ≤ s) (n : ℕ) : 0 < weight s n := by
  unfold weight
  exact add_pos_of_nonneg_of_pos (mul_nonneg hs (add_nonneg (Nat.cast_nonneg _) zero_le_one)) zero_lt_one

lemma rec_zero (s : ℝ) (n : ℕ) :
    original s 0 (n+1) 0 = weight s n * original s 0 n 0 := by
  simp [original,row,a.eq_3,a_zero s (show n < n+1 by omega),weight]
  ring_nf; simp

end DebSokal.Peel
