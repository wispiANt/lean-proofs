module

public import Joined.DirectionalJets
public import Joined.TrialDirection
public import Joined.TrialFourierRepresentation

@[expose] public section

open MeasureTheory
open scoped FourierTransform ContDiff

namespace Window.Pairs
noncomputable section

/-- The first spatial derivatives of the two trial weights in §32.4
have the same two Fourier representations. The bound scales with the
norm of the differentiation direction. -/
theorem trial_fourier_first_derivative (G : ℝ × ℝ → ℂ)
    (hG : ContDiff ℝ 8 G) (C c d : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hB : ∀ i ≤ 8, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i G p‖ ≤ C * Real.exp (-c*p.1^2))
    (hT : ∀ t w, 2 ≤ |w| → G (t,w) = G (t,2)) (u : ℝ × ℝ) :
    let V := WithLp 2 (ℝ × ℝ)
    let D (p : ℝ × ℝ) := ∫ s in Set.Ioc (0 : ℝ) 1, G (p-s • ((0 : ℝ),d))
    let L := (8 * (1 + 2 ^ (6 : ℕ))) * Real.sqrt (Real.pi/c) *
      (7*(∫ ξ : ℝ, ((1+‖ξ‖^2)^(2 : ℕ))⁻¹) +
        196*(∫ ξ : V, ((1+‖ξ‖^2)^(2 : ℕ))⁻¹))
    ∃ (line : ℝ → ℂ) (plane diff : V → ℂ),
      Integrable (fun ξ => (1+‖ξ‖^2) * ‖line ξ‖) ∧
      Integrable (fun ξ => (1+‖ξ‖^2) * ‖plane ξ‖) ∧
      Integrable (fun ξ => (1+‖ξ‖^2) * ‖diff ξ‖) ∧
      (∫ ξ, (1+‖ξ‖^2)*‖line ξ‖) + (∫ ξ, (1+‖ξ‖^2)*‖plane ξ‖) ≤ L*(C*‖u‖) ∧
      (∫ ξ, (1+‖ξ‖^2)*‖diff ξ‖) ≤ L*(C*‖u‖)*d ∧
      ∀ p : ℝ × ℝ,
        fderiv ℝ D p u = 𝓕⁻ line p.1 + 𝓕⁻ plane (WithLp.toLp 2 p) ∧
        fderiv ℝ (fun q => D q - D (q-(0,d))) p u = 𝓕⁻ diff (WithLp.toLp 2 p) := by
  intro V D L
  let H (p : ℝ × ℝ) := fderiv ℝ G p u
  let W : ((ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ u
  have hH : ContDiff ℝ 7 H := W.contDiff.comp (hG.fderiv_right (by norm_num))
  have hHB (i : ℕ) (hi : i ≤ 7) (p : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ i H p‖ ≤ (C*‖u‖)*Real.exp (-c*p.1^2) := by
    have hi' : i+1 ≤ 8 := by omega
    refine (directional_jet_bound G i (hG.of_le (by exact_mod_cast hi')) p u).trans ?_
    have hh := mul_le_mul_of_nonneg_left (hB (i+1) hi' p) (norm_nonneg u)
    convert hh using 1
    ring
  have hHT := trial_directional_tail G (hG.of_le (by norm_num)) hT u
  have hAvg (p : ℝ × ℝ) :
      fderiv ℝ D p u = ∫ s in Set.Ioc (0 : ℝ) 1, H (p-s • ((0 : ℝ),d)) := by
    refine trial_average_directional G (hG.of_le (by norm_num)) C d (fun q => ?_) p u
    have h := hB 1 (by omega) q
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))))
  have hD : ContDiff ℝ (7+1 : ℕ) D :=
    (trial_average_spatial_jets G 7 hG d C c hc.le hB).1
  have hshift (p : ℝ × ℝ) :
      fderiv ℝ (fun q => D (q-(0,d))) p = fderiv ℝ D (p-(0,d)) := by
    have h := (hD.differentiable (by norm_num) (p-((0 : ℝ),d))).hasFDerivAt
    have hh := h.comp p ((hasFDerivAt_id p).sub_const ((0 : ℝ),d))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using hh.fderiv
  have hDD : Differentiable ℝ D := hD.differentiable (by norm_num)
  obtain ⟨line,plane,diff,_,hl,hp,hdiff,hLp,hLd,hrep⟩ :=
    trial_fourier_average_representation H hH (C*‖u‖) c d (by positivity) hc hd hd₁ hHB hHT
  refine ⟨line,plane,diff,hl,hp,hdiff,hLp,hLd,?_⟩
  intro p
  obtain ⟨hfirst,hsecond⟩ := hrep p
  refine ⟨(hAvg p).trans hfirst, ?_⟩
  have hds : Differentiable ℝ (fun q : ℝ × ℝ => D (q-(0,d))) :=
    hDD.comp (differentiable_id.sub_const ((0 : ℝ),d))
  change (fderiv ℝ (D-fun q => D (q-(0,d))) p) u = _
  rw [fderiv_sub (hDD p) (hds p), hshift,
    _root_.sub_apply, hAvg p, hAvg (p-(0,d))]
  exact hsecond

end
end Window.Pairs
