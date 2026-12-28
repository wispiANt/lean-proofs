module

public import Chord.FiniteVariation
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Chord

theorem integrable_exp_of_ae_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {B : ℝ} (hB : ∀ᵐ y ∂P, |Z y| ≤ B) (s : ℝ) :
    Integrable (fun y => Real.exp (s*Z y)) P := by
  apply (integrable_const (Real.exp (|s| * B))).mono_nonneg
    (Real.measurable_exp.comp_aemeasurable (aemeasurable_const.mul hZ)).aestronglyMeasurable
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le
  · filter_upwards [hB] with y hy
    apply Real.exp_le_exp.mpr
    calc
      s*Z y ≤ |s*Z y| := le_abs_self _
      _ = |s| * |Z y| := abs_mul _ _
      _ ≤ |s| * B := mul_le_mul_of_nonneg_left hy (abs_nonneg _)

theorem hasDerivAt_mgf_of_ae_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {B : ℝ} (hB : ∀ᵐ y ∂P, |Z y| ≤ B) (s : ℝ) :
    HasDerivAt (mgf Z P) (∫ y, Z y*Real.exp (s*Z y) ∂P) s := by
  apply hasDerivAt_mgf
  have he : integrableExpSet Z P = Set.univ := Set.eq_univ_of_forall fun t =>
    integrable_exp_of_ae_bounded hZ hB t
  rw [he, interior_univ]
  trivial

noncomputable def tiltedProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (A : Set Ω) (s : ℝ) : ℝ :=
  mgf Z (P.restrict A) s / mgf Z P s

theorem hasDerivAt_tiltedProbability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {B : ℝ} (hB : ∀ᵐ y ∂P, |Z y| ≤ B) (A : Set Ω) (s : ℝ) :
    HasDerivAt (tiltedProbability P Z A)
      ((∫ y in A, Z y*Real.exp (s*Z y) ∂P) / mgf Z P s -
        tiltedProbability P Z A s * ((∫ y, Z y*Real.exp (s*Z y) ∂P) / mgf Z P s)) s := by
  have hN := hasDerivAt_mgf_of_ae_bounded (hZ.mono_measure Measure.restrict_le_self)
    (ae_restrict_of_ae hB (s := A)) s
  have hD := hasDerivAt_mgf_of_ae_bounded hZ hB s
  have hpos := mgf_pos (integrable_exp_of_ae_bounded hZ hB s)
  have h := hN.div hD hpos.ne'
  convert h using 1
  · rfl
  · unfold tiltedProbability
    field_simp
    simp_rw [mul_comm (Z _) s]
    ring

theorem tiltedProbability_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (A : Set Ω) : tiltedProbability P Z A 0 = P.real A := by
  rw [tiltedProbability, mgf_zero (X := Z) (μ := P), mgf_zero', div_one, measureReal_def,
    Measure.restrict_apply_univ, measureReal_def]

end Chord
