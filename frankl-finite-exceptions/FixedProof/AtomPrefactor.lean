module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Last

/-- Combine the location norm, the side-mean contrast and the cut atom.
The inputs are the three errors after their natural rescalings. -/
theorem atom_prefactor {k Δ W V σ φ ε : ℝ} (hε : 0 ≤ ε) (small : ε ≤ 1 / 2)
    (hV : 0 < V) (hσ : 0 < σ) (hφ : 0 < φ)
    (norm : |k / (σ * φ) - 1| ≤ ε)
    (contrast : |Δ * V - 1| ≤ ε)
    (atom : |W * (V * σ / φ) - 1| ≤ ε) :
    |k * Δ / W - σ ^ 2| ≤ 7 * ε * σ ^ 2 := by
  let x := k / (σ * φ)
  let y := Δ * V
  let z := W * (V * σ / φ)
  have xn := abs_le.mp norm
  have yn := abs_le.mp contrast
  have zn := abs_le.mp atom
  change -ε ≤ x - 1 ∧ x - 1 ≤ ε at xn
  change -ε ≤ y - 1 ∧ y - 1 ≤ ε at yn
  change -ε ≤ z - 1 ∧ z - 1 ≤ ε at zn
  have z0 : 0 < z := by linarith only [zn.1, small]
  have hW : 0 < W := pos_of_mul_pos_left z0 (by positivity)
  have diff : |x * y - z| ≤ (7 / 2) * ε := by
    have hxy : 0 ≤ x := by linarith only [xn.1, small]
    have ux : x ≤ 3 / 2 := by linarith only [xn.2, small]
    rw [show x * y - z = x * (y - 1) + (x - 1) + (1 - z) by ring]
    calc
      _ ≤ |x * (y - 1) + (x - 1)| + |1 - z| := abs_add_le _ _
      _ ≤ (|x * (y - 1)| + |x - 1|) + |1 - z| :=
        add_le_add_left (abs_add_le _ _) _
      _ ≤ (3 / 2 * ε + ε) + ε := by
        rw [abs_mul, abs_of_nonneg hxy, abs_sub_comm (1 : ℝ) z]
        gcongr
      _ = _ := by ring
  have ratio : |x * y / z - 1| ≤ 7 * ε := by
    rw [div_sub_one z0.ne', abs_div, abs_of_pos z0, div_le_iff₀ z0]
    refine diff.trans ?_
    have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ z by linarith only [zn.1, small])
      (show 0 ≤ 7 * ε by positivity)
    linarith only [this]
  have eq : σ ^ 2 * (x * y / z - 1) = k * Δ / W - σ ^ 2 := by
    unfold x y z
    field_simp [hW.ne', hσ.ne', hφ.ne', hV.ne']
  rw [← eq, abs_mul, abs_of_nonneg (sq_nonneg σ), mul_comm (σ ^ 2)]
  exact mul_le_mul_of_nonneg_right ratio (sq_nonneg σ)

end Last
