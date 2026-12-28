module

public import Mathlib.Tactic

@[expose] public section

namespace Location

/-- The signed reciprocal sums of the four mean cells for §19.2. The linear
term of the Stirling expansion uses the first sum and the cubic term uses the
second. The sampling fraction is p and the prefix fraction is x. -/
theorem benchmark_signed_reciprocals (n p x : ℝ) (hn : 0 < n)
    (hp : p ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) :
    let A := n * p * x
    let B := n * p * (1 - x)
    let C := n * (1 - p) * x
    let D := n * (1 - p) * (1 - x)
    let variance := n * p * (1 - p) * x * (1 - x)
    1 / A - 1 / B - 1 / C + 1 / D =
      (1 - 2 * x) * (1 - 2 * p) / variance ∧
    1 / A^2 - 1 / B^2 - 1 / C^2 + 1 / D^2 =
      (1 - 2 * x) * (1 - 2 * p) / variance^2 := by
  dsimp
  have hp' : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hx' : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  constructor <;> field_simp [hn.ne', hp.1.ne', hp', hx.1.ne', hx'] <;> ring

/-- The midpoint and skew corrections must both be retained when λ is
bounded. This identity extracts the numerator A(1−x) + Bx of the benchmark. -/
theorem benchmark_midpoint_skew (lam U x : ℝ) :
    lam + U * x - 1 / 2 - (1 - 2 * x) / 6 =
      (lam - 2 / 3) * (1 - x) + (lam + U - 1 / 3) * x := by
  ring

end Location
