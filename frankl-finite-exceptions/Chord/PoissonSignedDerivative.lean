module

public import Chord.PoissonSignedVariation
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! Passing the uniform signed-variation error estimate to a right
derivative without differentiating a family of background laws. -/

open MeasureTheory Filter Set
open scoped MeasureTheory Topology NNReal

namespace Chord

private theorem poissonLinearError_hasDerivAt_zero : HasDerivAt poissonLinearError 0 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).neg.exp
  have hm := (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have h₁ := ((h.mul hm).const_sub 1).const_mul (2 : ℝ)
  have h₂ := (hasDerivAt_id (0 : ℝ)).mul (h.const_sub 1)
  convert h₁.add h₂ using 1
  · rfl
  · simp

theorem hasDerivWithinAt_cutoff_of_signed_variation (P μ ν : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Set ℝ} (hA : MeasurableSet A)
    (Q : ℝ → Measure ℝ) (h₀ : (Q 0).real A = P.real A)
    (hQ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (B : Measure ℝ) (_ : IsProbabilityMeasure B),
      P = B ∗ compoundPoissonLaw (a*t).toNNReal μ ∧
      Q t = B ∗ compoundPoissonLaw (b*t).toNNReal ν) :
    HasDerivWithinAt (fun t : ℝ => (Q t).real A)
      (b*((P ∗ ν).real A-P.real A)-a*((P ∗ μ).real A-P.real A)) (Ici 0) 0 := by
  let D := b*((P ∗ ν).real A-P.real A)-a*((P ∗ μ).real A-P.real A)
  let F (t : ℝ) := (Q t).real A
  let E (t : ℝ) := poissonLinearError (a*t)+poissonLinearError (b*t)+
    2*(a*t+b*t)*(1-Real.exp (-(a*t)))
  have hE : HasDerivAt E 0 0 := by
    have hline (c : ℝ) : HasDerivAt (fun t : ℝ => c*t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have hp (c : ℝ) : HasDerivAt poissonLinearError 0 ((fun t : ℝ => c*t) 0) := by
      simpa using poissonLinearError_hasDerivAt_zero
    have hh := (((hline a).add (hline b)).const_mul (2 : ℝ)).mul (((hline a).neg.exp).const_sub 1)
    convert (((hp a).comp 0 (hline a)).add ((hp b).comp 0 (hline b))).add hh using 1
    · rfl
    · simp
  have hE₀ : E 0 = 0 := by simp [E,poissonLinearError]
  have hEt : Tendsto (fun t => E t/t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add,hE₀,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      hE.tendsto_slope_zero_right
  have Fbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), |F t-F 0-t*D| ≤ E t := by
    filter_upwards [hQ, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht₀
    obtain ⟨B,hB,hP,hQ'⟩ := ht
    have htpos : 0 < t := ht₀
    have hr : 0 ≤ a*t := mul_nonneg ha htpos.le
    have hs : 0 ≤ b*t := mul_nonneg hb htpos.le
    have H := poisson_cutoff_signed_variation B μ ν (a*t).toNNReal (b*t).toNNReal hA
    dsimp only at H
    rw [← hP,← hQ',Real.coe_toNNReal _ hr,Real.coe_toNNReal _ hs] at H
    change |(Q t).real A-(Q 0).real A-t*D| ≤ _
    rw [h₀]
    convert H using 2
    · dsimp [D]; ring
  rw [hasDerivWithinAt_iff_tendsto_slope,show Ici (0 : ℝ) \ {0} = Ioi 0 by ext; simp [lt_iff_le_and_ne,ne_comm]]
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ dist (slope F 0 t) D :=
    Eventually.of_forall fun _ => dist_nonneg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEt hpos
  filter_upwards [Fbound,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hF ht
  have htpos : 0 < t := ht
  rw [Real.dist_eq,slope_def_field,sub_zero,div_sub' htpos.ne',abs_div,abs_of_nonneg htpos.le]
  apply div_le_div_of_nonneg_right _ htpos.le
  exact hF

end Chord
