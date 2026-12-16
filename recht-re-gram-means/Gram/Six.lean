module

public import Gram.Real
public import Gram.Sums

@[expose] public section

open Matrix Finset Gram
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Six

lemma norm_sum (r : Bool) (v : Ix → Int)
    (hv : draws r 6 63 = diag v) (hm : ∀ i, 0 ≤ v i ∧ v i ≤ v 0) :
    ‖gramSum A r 6 univ‖ = (v 0 : ℝ) := by
  have full : labels 63 = univ := by decide +kernel
  rw [← full, ← bridge r 6 63 (by decide), hv, change_diag, l2_opNorm_diagonal]
  have nn (i : Ix) : (0 : ℝ) ≤ v i := by exact_mod_cast (hm i).1
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (nn 0)).mpr
    intro i
    rw [Real.norm_of_nonneg (nn i)]
    exact_mod_cast (hm i).2
  · simpa only [Real.norm_of_nonneg (nn 0)] using
      norm_le_pi_norm (fun i => (v i : ℝ)) 0

theorem iid_norm : ‖iid A 6‖ = (46656 : ℝ)⁻¹ * (iidDiag 0 : ℝ) := by
  rw [iid, norm_smul, norm_sum true iidDiag sum_r6 (by decide +kernel)]
  norm_num

theorem distinct_norm : ‖distinct A 6‖ = (720 : ℝ)⁻¹ * (distinctDiag 0 : ℝ) := by
  rw [distinct, norm_smul, norm_sum false distinctDiag sum_d63 (by decide +kernel)]
  norm_num [Nat.descFactorial]

theorem counterexample :
    ∃ X : Fin 6 → Mat 16, (∀ i, (X i).PosSemidef) ∧
      0 < ‖iid X 6‖ ∧ 1000080 * ‖iid X 6‖ < 1000000 * ‖distinct X 6‖ := by
  refine ⟨A, psd, ?_⟩
  rw [iid_norm, distinct_norm]
  norm_num [iidDiag, distinctDiag, vec]

end Six
