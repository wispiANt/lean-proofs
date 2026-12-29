module

public import GeneralPosition.Statements

@[expose] public section

open scoped ENNReal
namespace Cascade
variable {d : ℕ} {X : Finset (Point d)}

/-- Each order accounts for up to another d+1 points. -/
theorem ReayBound.prefix (h : ReayBound X) (r : ℕ) :
    (↑(min X.card (r * (d + 1))) : ℝ≥0∞) ≤ prefixSum X r := by
  induction r with
  | zero => simp [prefixSum]
  | succ r ih =>
    unfold prefixSum at *
    rw [Finset.sum_range_succ, Nat.succ_mul]
    by_cases hs : X.card ≤ r * (d + 1)
    · rw [min_eq_left hs] at ih
      rw [min_eq_left (by omega : X.card ≤ r * (d + 1) + (d + 1))]
      exact ih.trans (le_add_right le_rfl)
    let k := X.card - r * (d + 1) - 1
    obtain ⟨hne, hd⟩ := h (r+1) k (by omega) (by rw [Nat.add_sub_cancel]; unfold k; omega)
    have he : min X.card (r * (d + 1) + (d + 1)) =
        min X.card (r * (d + 1)) + (min k d + 1) := by unfold k; omega
    rw [he, Nat.cast_add, Nat.cast_add, Nat.cast_one, shifted, ite_eq_left hne]
    exact add_le_add ih (add_le_add_left hd _)

theorem ReayBound.kalai (h : ReayBound X) : KalaiBound X := by
  have hp := h.prefix X.card
  rwa [Nat.mul_succ, min_eq_left (by omega : X.card ≤ X.card * d + X.card)] at hp

theorem reay_implies_kalai : ReayGeneralPosition → KalaiGeneralPosition :=
  fun h d X hg => (h d X hg).kalai

end Cascade
