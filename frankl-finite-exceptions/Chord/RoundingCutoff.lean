module

public import Chord.RoundingMarks
public import Chord.BinaryCutoffMoment

@[expose] public section

/-! Centered moments of the original and the rounded sums on a
rounded cutoff, with the slope of the binomial tail as coefficient. -/

open MeasureTheory ProbabilityTheory
open scoped unitInterval ProbabilityTheory

namespace Chord

noncomputable def binomialSlope (n k : ℕ) (m : ℝ) : ℝ :=
  n.choose k * m^k * (1-m)^(n-k)

theorem rounding_cutoff_marks {n k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (m : I)
    (hm : (∫ y, y ∂μ) = m) {f : ℝ × I → ℝ} {v : ℝ}
    (hf : Integrable f (roundedTrial μ))
    (hf₀ : (∫ p in {p | roundOne p.1 p.2 = 0}, f p ∂roundedTrial μ) = v)
    (hf₁ : (∫ p in {p | roundOne p.1 p.2 = 1}, f p ∂roundedTrial μ) = -v) :
    (∫ y in {y : Fin (n+1) → ℝ × I | roundedSum y ≤ k}, ∑ i, f (y i)
      ∂roundingMeasure (n+1) μ) =
      binomialSlope n k m * (((n+1 : ℕ) : ℝ)*v) := by
  let P := roundedTrial μ
  let Q := roundingMeasure n μ
  let r (p : ℝ × I) := roundOne p.1 p.2
  let A := {y : Fin (n+1) → ℝ × I | roundedSum y ≤ k}
  let C₀ := {y : Fin n → ℝ × I | roundedSum y ≤ k}
  let C₁ := {y : Fin n → ℝ × I | 1 + roundedSum y ≤ k}
  have hC₁ : MeasurableSet C₁ :=
    measurableSet_le (measurable_const.add (measurable_roundedSum _)) measurable_const
  have hsub : C₁ ⊆ C₀ := by
    intro y hy
    change 1+roundedSum y ≤ (k : ℝ) at hy
    change roundedSum y ≤ (k : ℝ)
    linarith
  have hdiff : C₀ \ C₁ = roundedSum ⁻¹' {(k : ℝ)} := by
    ext y
    obtain ⟨j, hj⟩ := roundedSum_discrete y
    change (roundedSum y ≤ (k : ℝ) ∧ ¬ 1+roundedSum y ≤ (k : ℝ)) ↔ roundedSum y = (k : ℝ)
    rw [hj, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le, Nat.cast_le, Nat.cast_inj]
    omega
  have hatom : Q.real (roundedSum ⁻¹' {(k : ℝ)}) = binomialSlope n k m := by
    rw [← map_measureReal_apply (measurable_roundedSum n) (measurableSet_singleton _)]
    change ((roundingMeasure n μ).map roundedSum).real _ = _
    rw [rounding_rounded_law n μ hμ m hm, map_cast_binomial_real_singleton, binomialSlope]
  have hgap : Q.real C₀ - Q.real C₁ = binomialSlope n k m := by
    rw [← measureReal_sdiff hsub hC₁, hdiff, hatom]
  have hterm (i : Fin (n+1)) :
      (∫ y in A, f (y i) ∂roundingMeasure (n+1) μ) = v * binomialSlope n k m := by
    have h := integral_mark_at_binary_cutoff P r f measurable_roundOne hf
      (fun p => roundOne_mem p.1 p.2) hf₀ hf₁ i k
    change (∫ y in A, f (y i) ∂roundingMeasure (n+1) μ) = v * (Q.real C₀ - Q.real C₁) at h
    rwa [hgap] at h
  change (∫ y in A, ∑ i, f (y i) ∂roundingMeasure (n+1) μ) = _
  have hi (i : Fin (n+1)) : IntegrableOn (fun y => f (y i)) A (roundingMeasure (n+1) μ) :=
    ((measurePreserving_eval (fun _ : Fin (n+1) => P) i).integrable_comp_of_integrable hf).integrableOn
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem rounded_cutoff_centered_moments {n k : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1)
    (m : I) (hm : (∫ y, y ∂μ) = m) :
    let x := ((n+1 : ℕ) : ℝ) * m
    let C := {y : Fin (n+1) → ℝ × I | roundedSum y ≤ k}
    let P := roundingMeasure (n+1) μ
    let v := ∫ y, (y-(m : ℝ))^2 ∂μ
    (∫ y in C, x-unroundedSum y ∂P) = binomialSlope n k m * (((n+1 : ℕ) : ℝ)*v) ∧
      (∫ y in C, x-roundedSum y ∂P) =
        binomialSlope n k m * (((n+1 : ℕ) : ℝ)*(m*(1-(m : ℝ)))) := by
  let x := ((n+1 : ℕ) : ℝ) * m
  let C := {y : Fin (n+1) → ℝ × I | roundedSum y ≤ k}
  let P := roundingMeasure (n+1) μ
  have hI : Integrable (fun y : ℝ => y) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
  have hF : Integrable (fun p : ℝ × I => (m : ℝ)-p.1) (roundedTrial μ) :=
    (roundedTrial_fst μ).integrable_comp_of_integrable ((integrable_const _).sub hI)
  have hR : Integrable (fun p : ℝ × I => roundOne p.1 p.2) (roundedTrial μ) := by
    apply (integrable_const (1 : ℝ)).mono_nonneg measurable_roundOne.aestronglyMeasurable
    · apply ae_of_all
      intro p
      rcases roundOne_mem p.1 p.2 with h | h
      · change roundOne p.1 p.2 = 0 at h
        simp [h]
      · change roundOne p.1 p.2 = 1 at h
        simp [h]
    · apply ae_of_all
      intro p
      rcases roundOne_mem p.1 p.2 with h | h
      · change roundOne p.1 p.2 = 0 at h
        simp [h]
      · change roundOne p.1 p.2 = 1 at h
        simp [h]
  obtain ⟨hf₀, hf₁⟩ := roundedTrial_centered_original_mark μ hμ hm
  obtain ⟨hr₀, hr₁⟩ := roundedTrial_centered_rounded_mark μ hμ hm
  refine ⟨?_, ?_⟩
  · change (∫ y in C, x-unroundedSum y ∂P) = _
    have he (y : Fin (n+1) → ℝ × I) :
        x - unroundedSum y = ∑ i, ((m : ℝ)-(y i).1) := by
      rw [unroundedSum, Finset.sum_sub_distrib]
      simp [x]
    simp_rw [he]
    exact rounding_cutoff_marks μ hμ m hm hF hf₀ hf₁
  · change (∫ y in C, x-roundedSum y ∂P) = _
    have he (y : Fin (n+1) → ℝ × I) :
        x - roundedSum y = ∑ i, ((m : ℝ)-roundOne (y i).1 (y i).2) := by
      rw [roundedSum, Finset.sum_sub_distrib]
      simp [x]
    simp_rw [he]
    exact rounding_cutoff_marks μ hμ m hm ((integrable_const _).sub hR) hr₀ hr₁

end Chord
