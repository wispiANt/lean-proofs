module

public import PendantWheel

public section

/-!
# Proved solution

Comparator checks that each declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proofs are in `PendantWheel.Main`,
`PendantWheel.Upper`, `PendantWheel.Lower` and `PendantWheel.Cycle`
(which uses the ported library `FMS1`).
-/

namespace PendantWheel

/-- Unconditional bounds: `⌊log₅(n−1)⌋ ≤ M_F(n+1) ≤ 5(M_{C₆}(n)+2)+1` for `n ≥ 7`. -/
theorem pendant_wheel_bounds {n : ℕ} (size : 7 ≤ n) :
    Nat.log 5 (n - 1) ≤ M F (n + 1) ∧ M F (n + 1) ≤ 5 * (M C n + 2) + 1 :=
  ⟨lower size, upper size⟩

/-- `M_{C₆}(n) = O(log n)`: the upper bound of arXiv:2308.00498, Theorem 1.2, at `k = 6`. -/
theorem cycle_upper : CycleUpper :=
  cycleUpper

/-- `M_F(n) = Θ(log n)`. -/
theorem pendant_wheel_log : Theta (M F) (Nat.log 5) :=
  logarithmic cycleUpper

/-- Theorem 1.4 of arXiv:2311.18786 applies to the wheel: it implies `WheelLower`. -/
theorem theorem14_wheel (thm : Theorem14) : WheelLower :=
  wheelLower_of_theorem14 thm

/-- Conjecture 7.9 of arXiv:2602.12736 is false, given `M_W(n) = Ω(n)` (Theorem 1.4 of
arXiv:2311.18786 for the wheel). -/
theorem conjecture_7_9_false (wheel : WheelLower) : ¬ Conjecture79 :=
  disproof cycleUpper wheel

/-- Question 8.6 of arXiv:2311.18786 has a positive answer, given `M_W(n) = Ω(n)` (Theorem 1.4
of arXiv:2311.18786 for the wheel). -/
theorem question_8_6 (wheel : WheelLower) : Question86 :=
  answer cycleUpper wheel

end PendantWheel
