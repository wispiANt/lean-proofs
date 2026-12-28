module

public import Chord.RoundingSum

@[expose] public section

/-! The two centered marks of a single rounded trial. -/

open MeasureTheory
open scoped unitInterval

namespace Chord

private theorem roundedTrial_integral_mark (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Integrable f μ) (j : ℝ) :
    (∫ p in {p : ℝ × I | roundOne p.1 p.2 = j}, f p.1 ∂roundedTrial μ) =
      ∫ y, f y * (y * (if (1 : ℝ) = j then 1 else 0) +
        (1-y) * (if (0 : ℝ) = j then 1 else 0)) ∂μ := by
  classical
  let A := {p : ℝ × I | roundOne p.1 p.2 = j}
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_roundOne measurable_const
  change (∫ p in A, f p.1 ∂roundedTrial μ) = _
  rw [← integral_indicator hA]
  have h (p : ℝ × I) : A.indicator (fun t => f t.1) p =
      f p.1 * (if roundOne p.1 p.2 = j then 1 else 0) := by
    by_cases h' : p ∈ A
    · have hr : roundOne p.1 p.2 = j := h'
      simp [Set.indicator_of_mem h', hr]
    · have hr : roundOne p.1 p.2 ≠ j := h'
      simp [Set.indicator_of_notMem h', hr]
  simp_rw [h]
  exact roundedTrial_integral hμ f (fun z => if z = j then 1 else 0) hf

theorem roundedTrial_centered_original_mark (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : (∫ y, y ∂μ) = m) :
    let v := ∫ y, (y-m)^2 ∂μ
    (∫ p in {p : ℝ × I | roundOne p.1 p.2 = 0}, m - p.1 ∂roundedTrial μ) = v ∧
      (∫ p in {p : ℝ × I | roundOne p.1 p.2 = 1}, m - p.1 ∂roundedTrial μ) = -v := by
  let v := ∫ y, (y-m)^2 ∂μ
  have hy : Integrable (fun y : ℝ => y) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
  have hf : Integrable (fun y => m-y) μ := (integrable_const m).sub hy
  have h₀ : (∫ y, (m-y)*(1-y) ∂μ) = v := by
    have hcontact : ∀ᵐ y ∂μ, 1-y = 1-m-1*(y-m) := ae_of_all _ fun _ => by ring
    simpa [v] using integral_centered_contact μ hμ hm hcontact
  have h₁ : (∫ y, (m-y)*y ∂μ) = -v := by
    have heq : (fun y => (m-y)*y) = fun y => -((m-y)*(-y)) := by funext y; ring
    rw [heq, integral_neg]
    have hcontact : ∀ᵐ y ∂μ, -y = -m-1*(y-m) := ae_of_all _ fun _ => by ring
    rw [show (∫ y, (m-y)*(-y) ∂μ) = v from by
      simpa [v] using integral_centered_contact μ hμ hm hcontact]
  exact ⟨by simpa using (roundedTrial_integral_mark μ hμ hf 0).trans (by simpa using h₀),
    by simpa using (roundedTrial_integral_mark μ hμ hf 1).trans (by simpa using h₁)⟩

theorem roundedTrial_centered_rounded_mark (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : (∫ y, y ∂μ) = m) :
    (∫ p in {p : ℝ × I | roundOne p.1 p.2 = 0},
      m - roundOne p.1 p.2 ∂roundedTrial μ) = m*(1-m) ∧
    (∫ p in {p : ℝ × I | roundOne p.1 p.2 = 1},
      m - roundOne p.1 p.2 ∂roundedTrial μ) = -(m*(1-m)) := by
  have hi : Integrable (fun y : ℝ => y) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
  have one (j : ℝ) :
      (∫ p in {p : ℝ × I | roundOne p.1 p.2 = j},
        m - roundOne p.1 p.2 ∂roundedTrial μ) =
      (m-j) * (∫ y, y * (if (1 : ℝ) = j then 1 else 0) +
        (1-y)*(if (0 : ℝ) = j then 1 else 0) ∂μ) := by
    have hA : MeasurableSet {p : ℝ × I | roundOne p.1 p.2 = j} :=
      measurableSet_eq_fun measurable_roundOne measurable_const
    rw [setIntegral_congr_fun hA (fun p hp => by
      rw [show roundOne p.1 p.2 = j from hp]),
      ← integral_indicator hA, integral_indicator_const _ hA, smul_eq_mul, mul_comm]
    congr 1
    rw [← integral_indicator_one hA, integral_indicator hA]
    simpa using roundedTrial_integral_mark μ hμ (integrable_const (1 : ℝ)) j
  constructor
  · rw [one 0]
    simp only [sub_zero, one_ne_zero, ite_false, mul_zero, ite_true, mul_one, zero_add]
    rw [integral_sub (integrable_const _) hi, hm, integral_const, probReal_univ, one_smul]
  · rw [one 1]
    simp only [ite_true, mul_one, zero_ne_one, ite_false, mul_zero, add_zero, hm]
    ring

end Chord
