module

public import Chord.MeanMixture
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Chord

theorem contact_points_across_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] {m : ℝ}
    {C : Set ℝ} (hC : ∀ᵐ z ∂μ, z ∈ C)
    (hi : Integrable (fun z : ℝ => z) μ) (hm : (∫ z, z ∂μ) = m)
    (hnon : ¬ ∀ᵐ z ∂μ, z = m) :
    (∃ z ∈ C, z < m) ∧ (∃ z ∈ C, m < z) := by
  have heq : (∫ _z, m ∂μ) = ∫ z, z ∂μ := by simp [hm]
  constructor
  · by_contra! h
    have ha : (fun _ : ℝ => m) ≤ᵐ[μ] id := hC.mono fun z hz => h z hz
    exact hnon (((integral_eq_iff_of_ae_le (integrable_const m) hi ha).mp heq).symm)
  · by_contra! h
    have ha : id ≤ᵐ[μ] (fun _ : ℝ => m) := hC.mono fun z hz => h z hz
    exact hnon ((integral_eq_iff_of_ae_le hi (integrable_const m) ha).mp heq.symm)

/-- A mixture toward a contact point changes the total mean at speed
`(n+1)*(z-m)` and the quota probability at speed `-L*(n+1)*(z-m)`. -/
theorem iid_contact_perturbation {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    {m b L z : ℝ} (hm : (∫ y, y ∂μ) = m) (hz : z ∈ Set.Icc 0 1)
    (hcontact : iidLowerTail n μ (b-z) = iidLowerTail (n+1) μ b - L*(z-m)) :
    ∃ F : ℝ → ℝ, F 0 = iidLowerTail (n+1) μ b ∧
      HasDerivAt F (-L*((n+1 : ℕ)*(z-m))) 0 ∧
      ∀ t : ℝ≥0, t ≤ 1 →
        ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
          (∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) ∧
          (∫ y, y ∂ν) = m+(t : ℝ)*(z-m) ∧ F t = iidLowerTail (n+1) ν b := by
  obtain ⟨F, hF, hd, ht⟩ := iidLowerTail_mixture_curve n μ (Measure.dirac z) b
  simp only [integral_dirac, hcontact] at hd
  have hcoef : (n+1 : ℕ) * (iidLowerTail (n+1) μ b - L*(z-m) - iidLowerTail (n+1) μ b) =
      -L*((n+1 : ℕ)*(z-m)) := by ring
  rw [hcoef] at hd
  refine ⟨F, hF, hd, fun t ht₁ => ?_⟩
  let ν := t • Measure.dirac z + (1-t) • μ
  have hsum : t + (1-t) = 1 := add_tsub_cancel_of_le ht₁
  have hν : IsProbabilityMeasure ν := by
    constructor
    dsimp [ν]
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    change (↑t : ℝ≥0∞) * 1 + ↑(1-t : ℝ≥0) * 1 = 1
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hsum
  have hdirac : ∀ᵐ y ∂Measure.dirac z, y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_dirac_eq]
    exact hz
  have hsupp : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1 :=
    ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hdirac _, Measure.ae_smul_measure hμ _⟩
  refine ⟨ν, hν, hsupp, ?_, ht t ht₁⟩
  have hy : Integrable (fun y : ℝ => y) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
  have hδ : Integrable (fun y : ℝ => y) (Measure.dirac z) := integrable_dirac (by simp)
  have hi₁ : Integrable (fun y : ℝ => y) (t • Measure.dirac z) :=
    hδ.smul_measure ENNReal.coe_ne_top
  have hi₂ : Integrable (fun y : ℝ => y) ((1-t) • μ) :=
    hy.smul_measure ENNReal.coe_ne_top
  change (∫ y, y ∂(t • Measure.dirac z + (1-t) • μ)) = _
  rw [integral_add_measure hi₁ hi₂, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, hm, integral_dirac, NNReal.smul_def,
    NNReal.smul_def, NNReal.coe_sub ht₁, NNReal.coe_one]
  ring

theorem iid_two_sided_mean_perturbation {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    {m b L : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hnon : ¬ ∀ᵐ y ∂μ, y = m)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) =
      iidLowerTail (n+1) μ b - L*(y-m)) :
    ∃ aLow < (0 : ℝ), ∃ aHigh > (0 : ℝ), ∃ FLow FHigh : ℝ → ℝ,
      FLow 0 = iidLowerTail (n+1) μ b ∧ FHigh 0 = iidLowerTail (n+1) μ b ∧
      HasDerivAt FLow (-L) 0 ∧ HasDerivAt FHigh (-L) 0 ∧
      ∀ η ∈ Set.Icc aLow aHigh, ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
        (∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∫ y, y ∂ν) = m+η/(n+1 : ℕ) ∧
        (if η ≤ 0 then FLow η else FHigh η) = iidLowerTail (n+1) ν b := by
  let C := {y | y ∈ Set.Icc (0 : ℝ) 1 ∧ iidLowerTail n μ (b-y) =
    iidLowerTail (n+1) μ b - L*(y-m)}
  let d : ℝ := (n+1 : ℕ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hy : Integrable (fun y : ℝ => y) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
  obtain ⟨⟨zLow, hzLow, hl⟩, ⟨zHigh, hzHigh, hr⟩⟩ :=
    contact_points_across_mean μ (C := C) (hμ.and hcontact) hy hm hnon
  let aLow := d*(zLow-m)
  let aHigh := d*(zHigh-m)
  have haLow : aLow < 0 := mul_neg_of_pos_of_neg hd (sub_neg.mpr hl)
  have haHigh : 0 < aHigh := mul_pos hd (sub_pos.mpr hr)
  obtain ⟨GLow, hGLow, hdLow, hνLow⟩ := iid_contact_perturbation μ hμ hm hzLow.1 hzLow.2
  obtain ⟨GHigh, hGHigh, hdHigh, hνHigh⟩ := iid_contact_perturbation μ hμ hm hzHigh.1 hzHigh.2
  have hcomp {G : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (hG : HasDerivAt G (-L*a) 0) :
      HasDerivAt (fun η => G (η/a)) (-L) 0 := by
    have hi := (hasDerivAt_id (0 : ℝ)).div_const a
    have hG' : HasDerivAt G (-L*a) ((fun η : ℝ => η/a) 0) := by simpa using hG
    have hh := hG'.comp 0 (show HasDerivAt (fun η : ℝ => η/a) (1/a) 0 from hi)
    rw [show -L*a*(1/a) = -L by field_simp] at hh
    exact hh
  refine ⟨aLow, haLow, aHigh, haHigh, fun η => GLow (η/aLow), fun η => GHigh (η/aHigh),
    by simpa using hGLow, by simpa using hGHigh, hcomp haLow.ne hdLow, hcomp haHigh.ne' hdHigh, ?_⟩
  intro η hη
  have transport (z : ℝ) (a : ℝ) (ha : a = d*(z-m)) (ha₀ : a ≠ 0)
      (G : ℝ → ℝ)
      (hν : ∀ t : ℝ≥0, t ≤ 1 → ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
        (∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∫ y, y ∂ν) = m+(t : ℝ)*(z-m) ∧ G t = iidLowerTail (n+1) ν b)
      (h₀ : 0 ≤ η/a) (h₁ : η/a ≤ 1) :
      ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
        (∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∫ y, y ∂ν) = m+η/d ∧ G (η/a) = iidLowerTail (n+1) ν b := by
    let t : ℝ≥0 := ⟨η/a, h₀⟩
    obtain ⟨ν, hprob, hsupport, hmean, htail⟩ := hν t h₁
    refine ⟨ν, hprob, hsupport, hmean.trans ?_, htail⟩
    change m+(η/a)*(z-m) = m+η/d
    field_simp
    rw [ha]
    ring
  by_cases h : η ≤ 0
  · simp only [ite_eq_left h]
    exact transport zLow aLow rfl haLow.ne GLow hνLow (div_nonneg_of_nonpos h haLow.le)
      ((div_le_iff_of_neg haLow).mpr (by simpa using hη.1))
  · simp only [ite_eq_right h]
    exact transport zHigh aHigh rfl haHigh.ne' GHigh hνHigh (div_nonneg (le_of_not_ge h) haHigh.le)
      ((div_le_iff₀ haHigh).mpr (by simpa using hη.2))

end Chord
