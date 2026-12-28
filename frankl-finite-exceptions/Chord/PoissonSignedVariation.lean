module

public import Chord.PoissonVariationBound

@[expose] public section

/-! A uniform first-order estimate when a finite Poisson intensity is
removed and a different finite intensity is added. -/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

namespace Chord

private theorem probability_conv (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (P ∗ Q) :=
  (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable (fun q : ℝ × ℝ => q.1+q.2)).aemeasurable).mpr inferInstance

noncomputable def poissonLinearError (r : ℝ) : ℝ :=
  2*(1-Real.exp (-r)*(1+r))+r*(1-Real.exp (-r))

theorem poissonAverage_linear_error (r : ℝ≥0) (a : ℕ → ℝ)
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) :
    |poissonAverage r a-a 0-(r : ℝ)*(a 1-a 0)| ≤ poissonLinearError r := by
  let e := Real.exp (-(r : ℝ))
  let E := 1-e*(1+(r : ℝ))
  let u := poissonAverage r a-e*(a 0+(r : ℝ)*a 1)
  have hu : |u| ≤ E := poissonAverage_remainder r a ha
  have hr : 0 ≤ (r : ℝ) := r.coe_nonneg
  have he : 0 ≤ 1-e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  have hE : 0 ≤ E := (abs_nonneg _).trans hu
  have hA : |a 0| ≤ 1 := by rw [abs_of_nonneg (ha 0).1]; exact (ha 0).2
  have hB : |a 0-a 1| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith only [(ha 0).1,(ha 1).2],by linarith only [(ha 0).2,(ha 1).1]⟩
  have h₁ : |E*a 0| ≤ E := by
    rw [abs_mul,abs_of_nonneg hE]
    exact mul_le_of_le_one_right hE hA
  have h₂ : |(r : ℝ)*(1-e)*(a 0-a 1)| ≤ (r : ℝ)*(1-e) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hr he)]
    exact mul_le_of_le_one_right (mul_nonneg hr he) hB
  have heq : poissonAverage r a-a 0-(r : ℝ)*(a 1-a 0) =
      u-E*a 0+(r : ℝ)*(1-e)*(a 0-a 1) := by
    dsimp [u,E,e]
    ring
  rw [heq]
  have h := (abs_add_le (u-E*a 0) ((r : ℝ)*(1-e)*(a 0-a 1))).trans
    (add_le_add ((abs_sub_le u 0 (E*a 0)).trans (by simpa using add_le_add hu h₁)) h₂)
  simpa only [poissonLinearError, E, e, two_mul] using h

theorem conv_compoundPoissonLaw_linear_error (P μ : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] (r : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    |(P ∗ compoundPoissonLaw r μ).real A - P.real A -
      (r : ℝ)*((P ∗ μ).real A-P.real A)| ≤ poissonLinearError r := by
  let a (n : ℕ) := (P ∗ iidSumLaw n μ).real A
  have ha (n : ℕ) : a n ∈ Set.Icc (0 : ℝ) 1 := by
    let := probability_conv P (iidSumLaw n μ)
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have h₀ : a 0 = P.real A := by
    dsimp only [a]
    rw [iidSumLaw_zero,Measure.conv_dirac_zero]
  have h₁ : a 1 = (P ∗ μ).real A := by
    dsimp only [a]
    rw [iidSumLaw_one]
  rw [conv_compoundPoissonLaw_event P μ r hA, ← h₀, ← h₁]
  exact poissonAverage_linear_error r a ha

theorem poisson_cutoff_signed_variation (B μ ν : Measure ℝ)
    [IsProbabilityMeasure B] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r s : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    let P := B ∗ compoundPoissonLaw r μ
    let Q := B ∗ compoundPoissonLaw s ν
    |Q.real A - P.real A -
      ((s : ℝ)*((P ∗ ν).real A-P.real A) - (r : ℝ)*((P ∗ μ).real A-P.real A))| ≤
      poissonLinearError r + poissonLinearError s + 2*((r : ℝ)+s)*(1-Real.exp (-r)) := by
  let P := B ∗ compoundPoissonLaw r μ
  let Q := B ∗ compoundPoissonLaw s ν
  let e := 1-Real.exp (-(r : ℝ))
  let difference (R σ : Measure ℝ) := (R ∗ σ).real A-R.real A
  let ε₁ := P.real A-B.real A-(r : ℝ)*difference B μ
  let ε₂ := Q.real A-B.real A-(s : ℝ)*difference B ν
  have h₁ : |ε₁| ≤ poissonLinearError r := conv_compoundPoissonLaw_linear_error B μ r hA
  have h₂ : |ε₂| ≤ poissonLinearError s := conv_compoundPoissonLaw_linear_error B ν s hA
  have hd : |P.real A-B.real A| ≤ e := conv_compoundPoissonLaw_event_dist_le B μ r hA
  have hconv (σ : Measure ℝ) [IsProbabilityMeasure σ] :
      |(P ∗ σ).real A-(B ∗ σ).real A| ≤ e := by
    let := probability_conv B σ
    have he : P ∗ σ = (B ∗ σ) ∗ compoundPoissonLaw r μ := by
      dsimp [P]
      rw [Measure.conv_assoc,Measure.conv_comm (compoundPoissonLaw r μ) σ,← Measure.conv_assoc]
    rw [he]
    exact conv_compoundPoissonLaw_event_dist_le (B ∗ σ) μ r hA
  have hf (σ : Measure ℝ) [IsProbabilityMeasure σ] : |difference B σ-difference P σ| ≤ 2*e := by
    have he : difference B σ-difference P σ =
        (P.real A-B.real A)-((P ∗ σ).real A-(B ∗ σ).real A) := by dsimp [difference]; ring
    rw [he]
    have h := abs_sub_le (P.real A-B.real A) 0 ((P ∗ σ).real A-(B ∗ σ).real A)
    rw [sub_zero,zero_sub,abs_neg] at h
    exact h.trans (by simpa only [two_mul] using add_le_add hd (hconv σ))
  let H₁ := (s : ℝ)*(difference B ν-difference P ν)
  let H₂ := (r : ℝ)*(difference B μ-difference P μ)
  have hH₁ : |H₁| ≤ (s : ℝ)*(2*e) := by
    dsimp only [H₁]
    rw [abs_mul,abs_of_nonneg s.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (hf ν) s.coe_nonneg
  have hH₂ : |H₂| ≤ (r : ℝ)*(2*e) := by
    dsimp only [H₂]
    rw [abs_mul,abs_of_nonneg r.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (hf μ) r.coe_nonneg
  change |Q.real A-P.real A-((s : ℝ)*difference P ν-(r : ℝ)*difference P μ)| ≤ _
  have heq : Q.real A-P.real A-((s : ℝ)*difference P ν-(r : ℝ)*difference P μ) =
      (ε₂-ε₁)+(H₁-H₂) := by dsimp [ε₁,ε₂,H₁,H₂]; ring
  rw [heq]
  have hs₁ : |ε₂-ε₁| ≤ poissonLinearError s+poissonLinearError r := by
    have h := abs_sub_le ε₂ 0 ε₁
    simpa only [sub_zero,zero_sub,abs_neg] using h.trans
      (by simpa only [sub_zero,zero_sub,abs_neg] using add_le_add h₂ h₁)
  have hs₂ : |H₁-H₂| ≤ (s : ℝ)*(2*e)+(r : ℝ)*(2*e) := by
    have h := abs_sub_le H₁ 0 H₂
    simpa only [sub_zero,zero_sub,abs_neg] using h.trans
      (by simpa only [sub_zero,zero_sub,abs_neg] using add_le_add hH₁ hH₂)
  have h := (abs_add_le (ε₂-ε₁) (H₁-H₂)).trans (add_le_add hs₁ hs₂)
  convert h using 1
  dsimp [e]
  ring

end Chord
