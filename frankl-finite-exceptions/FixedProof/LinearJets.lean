module

public import FixedProof.NormalizedJets
public import FixedProof.DerivativeInterface

@[expose] public section

open Finset MeasureTheory Set
open scoped ContDiff

namespace Nonlinear
noncomputable section

variable {r : ℕ}

theorem smooth_matched (j : Fin r) (a κ Q : ℝ) :
    ContDiff ℝ ∞ (matchedWeight j a κ Q) := by
  have hw (b : ℝ) : ContDiff ℝ ∞ (gw b : (Fin r → ℝ) → ℝ) := by
    exact (contDiff_const.mul (radial_energy_growth (r := r)).1).exp
  unfold matchedWeight normalizedWeight
  exact ((hw a).div_const _).sub (contDiff_const.mul ((hw (4 * a)).div_const _))

theorem gaussian_to_weight {a : ℝ} (ha : 0 < a) :
    ∃ K > 0, ∀ x : Fin r → ℝ, Real.exp (-a * ‖x‖ ^ 2) ≤ K / (1 + ‖x‖ ^ 2) := by
  obtain ⟨K, K0, HK⟩ := polynomial_absorbed ha 2
  refine ⟨K, K0, fun x => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hx : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  calc
    _ ≤ (1 + ‖x‖) ^ 2 * Real.exp (-a * ‖x‖ ^ 2) := by
      rw [mul_comm (Real.exp _) (1 + ‖x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ ≤ K * Real.exp (-(a / 2) * ‖x‖ ^ 2) := HK _ (norm_nonneg _)
    _ ≤ K := by
      apply mul_le_of_le_one_right K0.le
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

/-- The remaining weight and all its spatial derivatives have Gaussian decay.
The dependence on the cutoff of the remaining linear system is exact. -/
theorem linear_weighted_jets (hr : 2 ≤ r) (j : Fin r) {aMin aMax δ α' α : ℝ}
    (hmin : 0 < aMin) (hδ : 0 < δ) :
    ∃ C > 0, ∀ {a κ Q : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      0 ≤ Q → 4 * a * Q ≤ 1 / 2 → ∀ k : Fin r,
      Last.Comp.Smo (linearSystem δ α' α (matchedWeight k a κ Q)) C := by
  let M := fun x : Fin r → ℝ => 1 - ∑ i, mask δ α' α i x
  have hM : Function.HasTemperateGrowth M := by
    exact (Function.HasTemperateGrowth.const 1).sub
      (Function.HasTemperateGrowth.sum fun i _ => mask_growth hδ α' α i)
  obtain ⟨C, C0, hC⟩ := normalized_cutoff_jets hr j j 3
    (B := 0) (C₀ := 0) (aMax := aMax) hM hmin le_rfl
  obtain ⟨K, K0, hK⟩ := gaussian_to_weight (r := r) (show 0 < aMin / 4 by positivity)
  refine ⟨C * K, by positivity, ?_⟩
  intro a κ Q ha ha' hκ hκ' hQ hq k
  let R := remainderWeight δ α' α (matchedWeight k a κ Q)
  have eq : R = fun x => matchedWeight k a κ Q x * M x := by
    funext x
    simp [R, remainderWeight, M, rowWeight, mul_sub, mul_sum]
  have smooth : ContDiff ℝ ∞ R := by rw [eq]; exact (smooth_matched k a κ Q).mul hM.1
  have wt : Last.Comp.Wt 3 R (C * K) := by
    apply wt_of_iterated smooth
    intro l hl x
    have eq' : R = cutoffWeight j j k M 0 0 a κ Q 0 := by
      rw [eq]
      funext x
      simp [cutoffWeight, slope]
    rw [eq']
    exact (hC ha ha' hκ hκ' hQ hq k 0 (by simp) 0 l hl x).trans
      ((mul_le_mul_of_nonneg_left (hK x) C0.le).trans_eq (by rw [mul_div_assoc]))
  constructor
  · have h := (wt.smul (0 : ℝ)).mono (by simpa using (mul_nonneg C0.le K0.le))
    change Last.Comp.Wt 3 (fun x => R x * 0) (C * K)
    simpa only [zero_mul, mul_zero] using h
  · intro z z'
    have h := wt.smul (z - z')
    rw [mul_comm |z - z'|] at h
    convert h using 1
    funext x
    unfold linearSystem R
    ring

end
end Nonlinear
