module

public import Joined.ContrastPositive

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Window.Pairs
noncomputable section

theorem small_tail_numeric (a δ K T : ℝ)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hT : 0 < T) :
    ∃ aTail : ℝ, 0 ≤ aTail ∧ ∃ V₀ : ℝ, 0 < V₀ ∧
      ∀ V : ℝ, 0 ≤ V → V ≤ V₀ →
      K * (2 * Real.exp (-aTail * δ + V * (a + aTail) ^ 2 / 2)) ≤ T := by
  let ε := T / (2 * (K + 1))
  have heps : 0 < ε := by dsimp [ε]; positivity
  let t₀ := (|Real.log ε| + 1) / δ
  have ht₀ : 0 ≤ t₀ := by dsimp [t₀]; positivity
  let Q := (a + t₀) ^ 2
  let U := 2 / (1 + Q)
  have hQ : 0 ≤ Q := sq_nonneg _
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨t₀, ht₀, U, hU, ?_⟩
  intro V hV hVU
  have hq : V * Q / 2 ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + Q)).mp hVU
    linarith
  have ht₀ : t₀ * δ = |Real.log ε| + 1 := by
    dsimp [t₀]
    exact div_mul_cancel₀ _ hδ.ne'
  have hle : -t₀ * δ + V * (a + t₀) ^ 2 / 2 ≤ Real.log ε := by
    have h := neg_le_abs (Real.log ε)
    change -t₀ * δ + V * Q / 2 ≤ _
    linarith only [ht₀, hq, h]
  calc
    _ ≤ K * (2 * Real.exp (Real.log ε)) := by gcongr
    _ = K * (2 * ε) := by rw [Real.exp_log heps]
    _ ≤ (K + 1) * (2 * ε) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T := by dsimp [ε]; field_simp

/-- The value, normalization, positivity and constant-tail clauses
of §32.3 hold uniformly for all sufficiently small variances.
The profiles and the local lower bound on the Gaussian weight are
fixed before choosing the variance threshold. -/
theorem contrast_positive_for_small_variance
    (H : ℝ≥0 → ℝ → ℝ) (l b A η : ℝ → ℝ) (κ C BH δ low V₁ : ℝ)
    (hκ : κ < 1) (hC : 0 ≤ C) (hBH : 0 ≤ BH)
    (hδ : 0 < δ) (hpositive : 0 < low) (hV₁ : 0 < V₁)
    (hlmeas : Measurable l) (hbmeas : Measurable b) (hAmeas : Measurable A) (hηcont : Continuous η)
    (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1) (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1)
    (hone : ∀ t, |t| ≤ δ / 2 → b t = 1)
    (hη : ∀ w, 0 ≤ η w ∧ η w ≤ 1) (hA : ∀ t, |A t| ≤ C * (1 + |t|))
    (hlsupp : ∀ t, |t| ≤ δ → l t = 0) (hbsupp : ∀ t, δ < |t| → b t = 0)
    (hηsupp : ∀ w, 2 ≤ |w| → η w = 0)
    (hH : ∀ v : ℝ≥0, (v : ℝ) ≤ V₁ → Measurable (H v) ∧
      (∀ t, 0 ≤ H v t ∧ H v t ≤ BH) ∧ (∀ t, |t| ≤ δ → low ≤ H v t) ∧
      (∫ t, H v t ∂gaussianReal 0 v = 1 - κ)) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ ∀ v : ℝ≥0, (v : ℝ) ≤ V₀ →
      let F := compensatedWeight (gaussianReal 0 v) (H v) l b A η κ
      (∀ t, F t 0 = 0 ∧ Differentiable ℝ (F t)) ∧
      (∀ t w, 0 ≤ deriv (F t) w) ∧
      (∀ w, ∫ t, F t w ∂gaussianReal 0 v = w) ∧
      (∀ t w, 2 ≤ |w| → deriv (F t) w = H v t / (1 - κ)) := by
  obtain ⟨aB, haB, VB, hVB, hBtail⟩ :=
    small_tail_numeric 0 (δ/2) 1 (1/2) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨aM, haM, VM, hVM, hMtail⟩ :=
    small_tail_numeric (2*C) δ (2 * (BH * Real.exp (2*C))) low hδ (by positivity) hpositive
  refine ⟨min V₁ (min VB VM), lt_min hV₁ (lt_min hVB hVM), ?_⟩
  intro v hv
  obtain ⟨hHmeas, hHv, hlow, hHmass⟩ := hH v (hv.trans (min_le_left ..))
  have hvB : (v : ℝ) ≤ VB := hv.trans ((min_le_right ..).trans (min_le_left ..))
  have hvM : (v : ℝ) ≤ VM := hv.trans ((min_le_right ..).trans (min_le_right ..))
  have hB := contrast_bump_mean_lower v b δ aB hbmeas hb hone haB
  have hb' := hBtail v v.coe_nonneg hvB
  simp only [one_mul, zero_add] at hb'
  have hbmass : 1/2 ≤ ∫ t, b t ∂gaussianReal 0 v := by linarith only [hB, hb']
  have hsmall := hMtail v v.coe_nonneg hvM
  refine compensated_gaussian_positivity v (H v) l b A η κ C BH δ low aM
    hκ hC hBH haM hHmeas hlmeas hbmeas hAmeas hηcont hHv hl hb hη hA
    hlsupp hbsupp hηsupp hlow hHmass hbmass ?_
  simpa only [mul_assoc] using hsmall

end
end Window.Pairs
