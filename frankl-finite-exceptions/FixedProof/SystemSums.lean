module

public import FixedProof.Penalty
public import FixedProof.Masks
public import FixedProof.Systems

@[expose] public section

open Finset MeasureTheory

namespace Nonlinear
noncomputable section

theorem nonlinear_sum {r : ℕ} (hr : 2 ≤ r) {C₀ δ α' α : ℝ} (hC₀ : 0 ≤ C₀)
    {W : (Fin r → ℝ) → ℝ} (hW : ∀ x, 0 ≤ W x) (i : Fin r) (x z : Fin r → ℝ)
    (hx : ∑ j, x j = 0) (hz : ∑ j, z j ≤ 0) :
    (∑ j, nonlinearSystem C₀ δ α' α W i j (z j) x) ≤ 0 := by
  unfold nonlinearSystem
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hW x) (mask_nonneg δ α' α i x))
    (Curved.system_sum hr (penalty_convex hC₀ (x i)) (add_penalty_mono C₀ (x i)) i x z hx hz)

theorem linear_sum {r : ℕ} {δ α' α : ℝ} (hδ : 0 < δ) (hα' : 0 ≤ α')
    (hgap : α' < α) (hα : α < 1) {W : (Fin r → ℝ) → ℝ} (hW : ∀ x, 0 ≤ W x)
    (x z : Fin r → ℝ) (hz : ∑ j, z j ≤ 0) :
    (∑ j, linearSystem δ α' α W (z j) x) ≤ 0 := by
  unfold linearSystem
  rw [← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (remainderWeight_nonneg hδ hα' hgap hα hW x) hz

end
end Nonlinear
