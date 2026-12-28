module

public import FixedProof.GaussianComparison

@[expose] public section

namespace Nonlinear
noncomputable section

/-- The cross error before the weighted residual moment is applied. -/
def readingTail (r : ℕ) (C₀ α δ Q₀ : ℝ) : ℝ :=
  if Q₀ = 0 then 0 else
    4 * ((r : ℝ) - 1) ^ 2 * Real.exp (3 * C₀) *
      Real.exp (-((1 - α / ((r : ℝ) - 1)) ^ 2 * δ ^ 2) / (4 * Q₀))

/-- An observable independent of the designations. Its upper and lower
terms can therefore be transferred together using the row likelihood. -/
def uniformCharge (lam C₀ C₁ δ tail y z : ℝ) : ℝ :=
  (if 2 * δ ≤ |y| then Curved.lowerWeight lam y (slope C₀ y) *
      penalty C₀ y (z - y) else 0) -
    tail * Curved.moment lam C₁ y (z - y)

private theorem weighted_penalty_quadratic {lo lam C₀ : ℝ}
    (hlo : 0 < lo) (hlam : lo ≤ lam) (hC₀ : 0 ≤ C₀) (y e : ℝ) :
    Curved.weight lam y * penalty C₀ y e ≤
      Real.exp (3 * C₀ + (3 * C₀) ^ 2 / (2 * lo)) * e ^ 2 := by
  have sq : 3 * C₀ * |y| ≤ lo / 2 * y ^ 2 + (3 * C₀) ^ 2 / (2 * lo) := by
    apply le_of_mul_le_mul_right _ hlo
    rw [add_mul, show (3 * C₀) ^ 2 / (2 * lo) * lo = (3 * C₀) ^ 2 / 2 by field_simp]
    nlinarith only [sq_nonneg (lo * |y| - 3 * C₀),
      congrArg (fun v : ℝ => lo ^ 2 * v) (sq_abs y)]
  have hi := mul_le_mul_of_nonneg_right hlam (sq_nonneg y)
  have ex : -lam * y ^ 2 / 2 + (3 * C₀ + 3 * C₀ * |y|) ≤
      3 * C₀ + (3 * C₀) ^ 2 / (2 * lo) := by nlinarith only [sq, hi]
  calc
    _ ≤ Curved.weight lam y *
        (Real.exp (3 * C₀) * Real.exp (3 * C₀ * |y|) * e ^ 2) :=
      mul_le_mul_of_nonneg_left (penalty_quadratic hC₀ y e) (Real.exp_pos _).le
    _ ≤ _ := by
      unfold Curved.weight
      rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ex) (sq_nonneg _)

theorem uniformCharge_quadratic {lo C₀ C₁ δ tail : ℝ}
    (hlo : 0 < lo) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (htail : 0 ≤ tail)
    {lam : ℝ} (hlam : lo ≤ lam) (y z : ℝ) :
    |uniformCharge lam C₀ C₁ δ tail y z| ≤
      (Real.exp (3 * C₀ + (3 * C₀) ^ 2 / (2 * lo)) + tail) * (z - y) ^ 2 := by
  have p0 := penalty_nonneg hC₀ y (z - y)
  have w0 : 0 ≤ Curved.weight lam y := (Real.exp_pos _).le
  have exp1 : Real.exp (-(slope C₀ y) / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith [slope_nonneg hC₀ y]
  have lower0 : 0 ≤ Curved.lowerWeight lam y (slope C₀ y) := by
    unfold Curved.lowerWeight
    exact mul_nonneg w0 (by linarith)
  have lower : Curved.lowerWeight lam y (slope C₀ y) ≤ Curved.weight lam y := by
    unfold Curved.lowerWeight
    exact mul_le_of_le_one_right w0 (by linarith [Real.exp_pos (-(slope C₀ y) / 2)])
  have mom0 : 0 ≤ Curved.moment lam C₁ y (z - y) := by unfold Curved.moment Curved.weight; positivity
  have mom : Curved.moment lam C₁ y (z - y) ≤ (z - y) ^ 2 := by
    unfold Curved.moment Curved.weight
    have h₁ : Real.exp (-lam * y ^ 2 / 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      linarith [mul_nonneg (hlo.le.trans hlam) (sq_nonneg y)]
    have h₂ : Real.exp (-C₁ * |y|) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      linarith [mul_nonneg hC₁ (abs_nonneg y)]
    exact (mul_le_of_le_one_right (by positivity) h₂).trans
      (mul_le_of_le_one_right (sq_nonneg _) h₁)
  unfold uniformCharge
  apply (abs_sub _ _).trans
  have hPos :
      |if 2 * δ ≤ |y| then Curved.lowerWeight lam y (slope C₀ y) * penalty C₀ y (z - y) else 0| ≤
        Real.exp (3 * C₀ + (3 * C₀) ^ 2 / (2 * lo)) * (z - y) ^ 2 := by
    split
    · rw [abs_of_nonneg (mul_nonneg lower0 p0)]
      exact (mul_le_mul_of_nonneg_right lower p0).trans (weighted_penalty_quadratic hlo hlam hC₀ _ _)
    · simp
      positivity
  rw [abs_of_nonneg (mul_nonneg htail mom0), add_mul]
  exact add_le_add hPos (mul_le_mul_of_nonneg_left mom htail)

theorem gaussian_uniformCharge_lower {r : ℕ} (hr : 3 ≤ r) {lo hi C₀ α' α : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hC₀ : 8 * hi ≤ C₀)
    (hα' : 1 / ((r : ℝ) - 1) < α') (hgap : α' < α) (hα : α < 1) :
    ∃ κ > 0, κ ≤ 1 / 4 ∧ ∀ {C₁ : ℝ}, 0 ≤ C₁ → ∀ {δ : ℝ}, 0 < δ →
      ∃ qmax > 0, ∀ {lam Q Q₀ : ℝ}, lo ≤ lam → lam ≤ hi → 0 ≤ Q → Q ≤ Q₀ → Q₀ ≤ qmax →
        ∀ (i j : Fin r) (y z : ℝ),
        let W := matchedWeight j (radialRate r lam) κ Q
        uniformCharge lam C₀ C₁ δ (readingTail r C₀ α δ Q₀) y z ≤
          distinguishedMean δ α' α i Q W y * penalty C₀ y (z - y) -
            crossMean C₀ δ α' α i Q W y z := by
  obtain ⟨κ, hk, hk', H⟩ := gaussian_comparison hr hlo hhi hC₀ hα' hgap hα
  have cp : 0 ≤ C₀ := by linarith
  refine ⟨κ, hk, hk', ?_⟩
  intro C₁ C10 δ δ0
  obtain ⟨qmax, hqmax, h⟩ := H C10 δ0
  refine ⟨qmax, hqmax, ?_⟩
  intro lam Q Q₀ hlam hlam' Q0 hQQ hq i j y z W
  have f := h hlam hlam' Q0 hQQ hq i j y z
  have hp := penalty_nonneg cp y (z - y)
  unfold uniformCharge
  apply sub_le_sub
  · split
    · rename_i hf
      exact mul_le_mul_of_nonneg_right (f.2.1 hf) hp
    · exact mul_nonneg f.1 hp
  · by_cases e : Q₀ = 0
    · rw [f.2.2.1 e]
      simp [readingTail, e]
    · have pos : 0 < Q₀ := lt_of_le_of_ne (Q0.trans hQQ) (Ne.symm e)
      simpa only [readingTail, ite_eq_right e, Curved.moment] using f.2.2.2.1 pos

end
end Nonlinear
