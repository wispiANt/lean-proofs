module

public import Tuza32.Class6Spec
public import Tuza32.Fill

@[expose] public section

/-!
# Tuza 32: `P(n)` for every `n ≡ 6 (mod 12)`, `n ≥ 18`

The designs come from DesignSpec.lean and Fill.lean (`Fill.fdesign` for `n ≥ 54 = classStart 6`, `Fill.fdesign_small` for
`n = 18, 30, 42`); the margin argument is `Class6Spec.P_class6_fspec`.
-/

namespace Tuza32.Margin

open Tuza32.Spec Tuza32.Fill

/-- **`P(n)` for `n ≡ 6 (mod 12)`, `n ≥ 18`.** Every tournament on `n` vertices has at least
`g(n) = ⌈⌊(n-1)²/4⌋/2⌉` arc-disjoint transitive triangles. -/
theorem P_class6 (n : ℕ) (hn : n % 12 = 6) (h18 : 18 ≤ n) : NuLB n (gN n) := by
  by_cases h54 : 54 ≤ n
  · obtain ⟨B, hB⟩ := fdesign n (by omega) (by rw [hn]; exact h54)
    exact P_class6_fspec n hn h18 hB
  · have h3 : n = 18 ∨ n = 30 ∨ n = 42 := by omega
    obtain ⟨B, hB⟩ := fdesign_small n (by rcases h3 with rfl | rfl | rfl <;> simp)
    exact P_class6_fspec n hn h18 hB

end Tuza32.Margin
