module

public import Joined.CappedMoments

@[expose] public section

/-! Score and mass guarantees after the directional mean correction (§4.1). -/

open MeasureTheory Filter

noncomputable section

namespace Diffuse

/-- A mean correction that removes at most an `η/(8A)` fraction at each
point preserves the required score margin after normalization. -/
theorem price_reweight_scores {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {q : ℕ} (a : Fin q → Ω → ℝ)
    (H A η : ℝ) (hH : 0 ≤ H) (hA : 1 ≤ A) (hη : 0 < η) (hη₁ : η ≤ 1)
    (ha : ∀ j, AEStronglyMeasurable (a j) μ)
    (haA : ∀ j, ∀ᵐ x ∂μ, |a j x| ≤ A)
    (hscore : ∀ j, (15 / 8) * η ≤ ∫ x, a j x ∂μ)
    (hmassLo : 1 - η / (8 * A) ≤ μ.real Set.univ)
    (hmassHi : μ.real Set.univ ≤ 1 + η / (8 * A))
    (θ : Ω → ℝ) (hθ : AEStronglyMeasurable θ μ)
    (hθB : ∀ᵐ x ∂μ, 1 - η / (8 * A) ≤ θ x ∧ θ x ≤ 1) :
    let M := ∫ x, θ x ∂μ
    (1 / 2 : ℝ) ≤ M ∧ M ≤ 1 + η / (8 * A) ∧
    (∀ j, (7 / 5 : ℝ) * η ≤ (∫ x, θ x * a j x ∂μ) / M) ∧
    (∀ᵐ x ∂μ, H * θ x / M ≤ 2 * H) := by
  let κ := η / (8 * A)
  intro M
  have hA₀ : 0 < A := by linarith
  have hκ₀ : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ₁ : κ ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * A)).mpr
    linarith
  have hθ₀ : ∀ᵐ x ∂μ, 0 ≤ θ x := hθB.mono fun _ hx => by linarith [hx.1]
  have hθI : Integrable θ μ := by
    apply (memLp_top_of_bound hθ 1 ?_).integrable le_top
    filter_upwards [hθB, hθ₀] with x hx hx₀
    simpa only [Real.norm_of_nonneg hx₀] using hx.2
  have hMlo : 1 / 2 ≤ M := by
    have hlo : (1 - κ) * μ.real Set.univ ≤ M := by
      rw [mul_comm, ← smul_eq_mul, ← integral_const]
      exact integral_mono_ae (integrable_const _) hθI (hθB.mono fun _ hx => hx.1)
    have h : (1 - κ) ^ 2 ≤ (1 - κ) * μ.real Set.univ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hmassLo (by linarith)
    nlinarith [sq_nonneg κ]
  have hMhi : M ≤ 1 + κ := by
    have h := integral_mono_ae hθI (integrable_const (1 : ℝ)) (hθB.mono fun _ hx => hx.2)
    rw [integral_const, smul_eq_mul, mul_one] at h
    exact h.trans hmassHi
  have hM₀ : 0 < M := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hMlo
  refine ⟨hMlo, hMhi, fun j => ?_, ?_⟩
  · have haj : Integrable (a j) μ := by
      exact (memLp_top_of_bound (ha j) A (by simpa [Real.norm_eq_abs] using haA j)).integrable le_top
    have hθa : Integrable (fun x => θ x * a j x) μ := by
      apply (memLp_top_of_bound (hθ.mul (ha j)) A ?_).integrable le_top
      filter_upwards [hθB, hθ₀, haA j] with x hx hpos ha'
      change ‖θ x * a j x‖ ≤ A
      rw [norm_mul, Real.norm_of_nonneg hpos]
      exact mul_le_of_le_one_left (by positivity) hx.2 |>.trans (by simpa [Real.norm_eq_abs])
    have hpoint : ∀ᵐ x ∂μ, a j x - θ x * a j x ≤ κ * A := by
      filter_upwards [hθB, haA j] with x ht hx
      rw [← one_sub_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (by linarith [ht.2])).trans
        (mul_le_mul_of_nonneg_right (show 1 - θ x ≤ κ by dsimp [κ]; linarith [ht.1]) hA₀.le)
    have hcor := integral_mono_ae (haj.sub hθa) (integrable_const _) hpoint
    change (∫ x, a j x - θ x * a j x ∂μ) ≤ _ at hcor
    rw [integral_sub haj hθa, integral_const, smul_eq_mul] at hcor
    have hκA : κ * A = η / 8 := by dsimp [κ]; field_simp
    rw [hκA] at hcor
    have hμ : μ.real Set.univ ≤ 9 / 8 := hmassHi.trans (by linarith)
    have hM : M ≤ 9 / 8 := hMhi.trans (by linarith)
    apply (le_div_iff₀ hM₀).mpr
    nlinarith [hscore j, mul_le_mul_of_nonneg_right hμ (show 0 ≤ η / 8 by positivity),
      mul_le_mul_of_nonneg_left hM (show 0 ≤ (7 / 5 : ℝ) * η by positivity)]
  · filter_upwards [hθB] with x hx
    apply (div_le_iff₀ hM₀).mpr
    exact (mul_le_of_le_one_right hH hx.2).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hMlo hH])

end Diffuse
