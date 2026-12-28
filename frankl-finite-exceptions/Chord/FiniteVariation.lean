module

public import Chord.FirstVariation
public import Chord.MixtureDerivative
public import Chord.PoissonApproximation

@[expose] public section

/-! The supporting line for a maximizer of the closed lower-tail
probability among iid laws with a fixed first moment. -/

open MeasureTheory
open scoped NNReal

namespace Chord

noncomputable def iidLowerTail (d : ℕ) (μ : Measure ℝ) (b : ℝ) : ℝ :=
  (iidSumLaw d μ).real (Set.Iic b)

private theorem measurableSet_sum_le {d : ℕ} (b : ℝ) :
    MeasurableSet {ω : Fin d → ℝ | ∑ i, ω i ≤ b} :=
  measurableSet_le (measurable_iidSum d) measurable_const

theorem iidLowerTail_eq (d : ℕ) (μ : Measure ℝ) (b : ℝ) :
    iidLowerTail d μ b = (Measure.pi (fun _ : Fin d => μ)).real {ω | ∑ i, ω i ≤ b} := by
  rw [iidLowerTail, iidSumLaw, map_measureReal_apply (measurable_iidSum d) measurableSet_Iic]
  rfl

private theorem singleton_replacement (n : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b : ℝ) (i : Fin (n + 1)) :
    (Measure.pi (fun j : Fin (n + 1) => if j ∈ ({i} : Finset _) then ν else μ)).real
      {ω | ∑ j, ω j ≤ b} = ∫ z, iidLowerTail n μ (b - z) ∂ν := by
  let ρ (j : Fin (n + 1)) := if j ∈ ({i} : Finset _) then ν else μ
  have hρ (j : Fin (n + 1)) : IsProbabilityMeasure (ρ j) := by
    dsimp [ρ]
    split <;> infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hm := measurePreserving_piFinSuccAbove ρ i
  have hi : ρ i = ν := by simp [ρ]
  have hj (j : Fin n) : ρ (i.succAbove j) = μ := by simp [ρ, Fin.succAbove_ne]
  have hmap : (Measure.pi ρ).map e = ν.prod (Measure.pi (fun _ : Fin n => μ)) := by
    change (Measure.pi ρ).map (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) = _
    rw [hm.map_eq, hi, show (fun j => ρ (i.succAbove j)) = (fun _ => μ) from funext hj]
  let B := {p : ℝ × (Fin n → ℝ) | p.1 + ∑ j, p.2 j ≤ b}
  have hB : MeasurableSet B := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have hpre : e ⁻¹' B = {ω | ∑ j, ω j ≤ b} := by
    ext ω
    change _ + ∑ j : Fin n, ω (i.succAbove j) ≤ b ↔ _
    exact congrArg (· ≤ b) (Fin.sum_univ_succAbove ω i).symm |>.to_iff
  change (Measure.pi ρ).real _ = _
  rw [← hpre, ← map_measureReal_apply e.measurable hB, hmap, ← integral_indicator_one hB]
  rw [integral_prod (μ := ν) (ν := Measure.pi (fun _ : Fin n => μ))
    (B.indicator (1 : (ℝ × (Fin n → ℝ)) → ℝ)) ((integrable_const _).indicator hB)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [iidLowerTail_eq]
  let C := {ω : Fin n → ℝ | ∑ j, ω j ≤ b - z}
  rw [← integral_indicator_one (measurableSet_sum_le (b - z))]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  dsimp only
  have heq : (z, ω) ∈ B ↔ ω ∈ C := by
    change z + (∑ j, ω j) ≤ b ↔ (∑ j, ω j) ≤ b - z
    rw [le_sub_iff_add_le, add_comm z]
  change B.indicator (1 : (ℝ × (Fin n → ℝ)) → ℝ) (z, ω) =
    C.indicator (1 : (Fin n → ℝ) → ℝ) ω
  by_cases h : ω ∈ C
  · simp [Set.indicator_of_mem h, Set.indicator_of_mem (heq.mpr h)]
  · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (heq.not.mpr h)]

theorem iidLowerTail_integral (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    (∫ z, iidLowerTail n μ (b - z) ∂μ) = iidLowerTail (n + 1) μ b := by
  classical
  rw [← singleton_replacement n μ μ b (0 : Fin (n + 1)), iidLowerTail_eq]
  simp

theorem integral_lowerTail_le_of_mixture_max (n : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b : ℝ)
    (hmax : ∀ t : ℝ≥0, t ≤ 1 →
      iidLowerTail (n + 1) (t • ν + (1-t) • μ) b ≤ iidLowerTail (n + 1) μ b) :
    (∫ z, iidLowerTail n μ (b - z) ∂ν) ≤ iidLowerTail (n + 1) μ b := by
  classical
  let A := {ω : Fin (n + 1) → ℝ | ∑ j, ω j ≤ b}
  let a (s : Finset (Fin (n + 1))) :=
    (Measure.pi (fun j => if j ∈ s then ν else μ)).real A
  have h₀ : a ∅ = iidLowerTail (n + 1) μ b := by simp [a, A, iidLowerTail_eq]
  have h₁ (i : Fin (n + 1)) : a {i} = ∫ z, iidLowerTail n μ (b - z) ∂ν :=
    singleton_replacement n μ ν b i
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : mixturePolynomial a t ≤ a ∅ := by
    let t' : ℝ≥0 := ⟨t, ht.1⟩
    have ht' : t' ≤ 1 := ht.2
    have h := hmax t' ht'
    rw [iidLowerTail_eq] at h
    rw [← h₀] at h
    rw [pi_mixture_probability (fun _ => μ) (fun _ => ν) A t' ht'] at h
    exact h
  have h := mixturePolynomial_slope_nonpos hm
  simpa only [h₀, h₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_le_mul_iff_right₀ (show (0 : ℝ) < (n + 1 : ℕ) by positivity)] using h

theorem iidLowerTail_mixture_curve (n : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b : ℝ) :
    ∃ F : ℝ → ℝ, F 0 = iidLowerTail (n+1) μ b ∧
      HasDerivAt F ((n+1 : ℕ) *
        ((∫ z, iidLowerTail n μ (b-z) ∂ν) - iidLowerTail (n+1) μ b)) 0 ∧
      ∀ t : ℝ≥0, t ≤ 1 → F t = iidLowerTail (n+1) (t • ν + (1-t) • μ) b := by
  classical
  let A := {ω : Fin (n+1) → ℝ | ∑ j, ω j ≤ b}
  let a (s : Finset (Fin (n+1))) :=
    (Measure.pi (fun j => if j ∈ s then ν else μ)).real A
  have h₀ : a ∅ = iidLowerTail (n+1) μ b := by simp [a, A, iidLowerTail_eq]
  have h₁ (i : Fin (n+1)) : a {i} = ∫ z, iidLowerTail n μ (b-z) ∂ν :=
    singleton_replacement n μ ν b i
  refine ⟨mixturePolynomial a, (mixturePolynomial_zero a).trans h₀, ?_, ?_⟩
  · have h := hasDerivAt_mixturePolynomial a
    rw [h₀, Finset.sum_congr rfl (fun i _ => h₁ i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sub] at h
    exact h
  · intro t ht
    rw [iidLowerTail_eq]
    exact (pi_mixture_probability (fun _ => μ) (fun _ => ν) A t ht).symm

end Chord
