module

public import Chord.FiniteVariation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Chord

private theorem integrable_of_unit_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun z : ℝ => z) μ :=
  (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
    (h.mono fun _ hl => hl.1) (h.mono fun _ hl => hl.2)

/-- Maximality over all laws on the unit interval with the given mean. -/
def IsMaximizingIID (d : ℕ) (b m : ℝ) (μ : Measure ℝ) : Prop :=
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ᵐ z ∂ν, z ∈ Set.Icc (0 : ℝ) 1) →
    (∫ z, z ∂ν) = m → iidLowerTail d ν b ≤ iidLowerTail d μ b

private theorem integral_lowerTail_le_of_max {n : ℕ} {b m : ℝ}
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1) (hν : ∀ᵐ z ∂ν, z ∈ Set.Icc (0 : ℝ) 1)
    (hμm : (∫ z, z ∂μ) = m) (hνm : (∫ z, z ∂ν) = m)
    (hmax : IsMaximizingIID (n + 1) b m μ) :
    (∫ z, iidLowerTail n μ (b - z) ∂ν) ≤ iidLowerTail (n + 1) μ b := by
  apply integral_lowerTail_le_of_mixture_max
  intro t ht
  have hsum : t + (1 - t) = 1 := add_tsub_cancel_of_le ht
  have hmix : IsProbabilityMeasure (t • ν + (1 - t) • μ) := by
    constructor
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    change (↑t : ℝ≥0∞) * 1 + ↑(1-t : ℝ≥0) * 1 = 1
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hsum
  apply hmax
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hν _, Measure.ae_smul_measure hμ _⟩
  · have hm : (t : ℝ) + ((1 - t : ℝ≥0) : ℝ) = 1 := by exact_mod_cast hsum
    have hi₁ : Integrable (fun z : ℝ => z) (t • ν) :=
      (integrable_of_unit_support ν hν).smul_measure ENNReal.coe_ne_top
    have hi₂ : Integrable (fun z : ℝ => z) ((1-t) • μ) :=
      (integrable_of_unit_support μ hμ).smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure hi₁ hi₂, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, hνm, hμm]
    simp only [NNReal.smul_def, smul_eq_mul, ← add_mul, hm, one_mul]

private theorem lowerTail_integrable (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun z => iidLowerTail n μ (b - z)) ν := by
  have hm : Antitone (fun z => iidLowerTail n μ (b - z)) := fun _ _ h =>
    measureReal_mono (Set.Iic_subset_Iic.mpr (sub_le_sub_left h _))
  exact (integrable_const (1 : ℝ)).mono_nonneg hm.measurable.aestronglyMeasurable
    (ae_of_all _ fun _ => measureReal_nonneg) (ae_of_all _ fun _ => measureReal_le_one)

private theorem test_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} {b m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1) (hμm : (∫ z, z ∂μ) = m)
    (hmax : IsMaximizingIID (n + 1) b m μ) :
    iidLowerTail n μ (b - m) ≤ iidLowerTail (n + 1) μ b := by
  have h := integral_lowerTail_le_of_max μ (Measure.dirac m) hμ
    (by rw [ae_dirac_eq]; exact hm) hμm (by simp) hmax
  simpa using h

private theorem test_twoPoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} {b m : ℝ} (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1)
    (hμm : (∫ z, z ∂μ) = m) (hmax : IsMaximizingIID (n + 1) b m μ)
    (l u : ℝ) (hl : 0 ≤ l) (hlm : l < m) (hmu : m < u) (hu : u ≤ 1) :
    (u - m) * iidLowerTail n μ (b - l) + (m - l) * iidLowerTail n μ (b - u) ≤
      (u - l) * iidLowerTail (n + 1) μ b := by
  have hden : 0 < u - l := sub_pos.mpr (hlm.trans hmu)
  let t : ℝ≥0 := ⟨(u - m) / (u - l), div_nonneg (sub_nonneg.mpr hmu.le) hden.le⟩
  let s : ℝ≥0 := ⟨(m - l) / (u - l), div_nonneg (sub_nonneg.mpr hlm.le) hden.le⟩
  have hts : t + s = 1 := by
    apply NNReal.eq
    change (u - m)/(u - l) + (m - l)/(u - l) = 1
    field_simp
    ring
  let ν := t • Measure.dirac l + s • Measure.dirac u
  have hν : IsProbabilityMeasure ν := by
    constructor
    change (t • Measure.dirac l + s • Measure.dirac u) Set.univ = 1
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    change (↑t : ℝ≥0∞) * 1 + ↑s * 1 = 1
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hts
  have hsupp : ∀ᵐ z ∂ν, z ∈ Set.Icc (0 : ℝ) 1 := by
    change ∀ᵐ z ∂(t • Measure.dirac l + s • Measure.dirac u), z ∈ Set.Icc (0 : ℝ) 1
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq, hl, hlm.le.trans (hmu.le.trans hu)]) _,
      Measure.ae_smul_measure (by simp [ae_dirac_eq, hl.trans (hlm.le.trans hmu.le), hu]) _⟩
  have hIntegral (f : ℝ → ℝ) :
      (∫ z, f z ∂ν) = ((u - m)/(u - l))*f l + ((m - l)/(u - l))*f u := by
    change (∫ z, f z ∂(t • Measure.dirac l + s • Measure.dirac u)) = _
    have hi₁ : Integrable f (t • Measure.dirac l) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hi₂ : Integrable f (s • Measure.dirac u) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure hi₁ hi₂, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    rfl
  have hmean : (∫ z, z ∂ν) = m := by
    rw [hIntegral _]
    field_simp
    ring
  have h := integral_lowerTail_le_of_max μ ν hμ hsupp hμm hmean hmax
  rw [hIntegral _] at h
  calc
    _ = (u - l) * (((u - m)/(u - l)) * iidLowerTail n μ (b - l) +
        ((m - l)/(u - l)) * iidLowerTail n μ (b - u)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hden.le

theorem maximizingIID_supporting_line {n : ℕ} {b m : ℝ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, z ∈ Set.Icc (0 : ℝ) 1)
    (hμm : (∫ z, z ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hmax : IsMaximizingIID (n + 1) b m μ) :
    ∃ L, (∀ z ∈ Set.Icc (0 : ℝ) 1,
      iidLowerTail n μ (b - z) ≤ iidLowerTail (n + 1) μ b - L * (z - m)) ∧
      ∀ᵐ z ∂μ, iidLowerTail n μ (b - z) = iidLowerTail (n + 1) μ b - L * (z - m) := by
  let φ z := iidLowerTail n μ (b - z)
  obtain ⟨L, hL⟩ := supporting_line_of_two_point_tests φ hm₀ hm₁
    (test_dirac μ ⟨hm₀.le, hm₁.le⟩ hμ hμm hmax) (test_twoPoint μ hμ hμm hmax)
  exact ⟨L, hL, supporting_line_ae_contact μ φ (lowerTail_integrable n μ b μ)
    hμ hμm (iidLowerTail_integral n μ b) hL⟩

end Chord
