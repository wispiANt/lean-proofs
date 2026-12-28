module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! Selection with separate scalar variance and vector moment bounds. -/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace Diffuse

private theorem chebyshev_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : MemLp X 2 μ) (b : ℝ) (hb : 0 < b) :
    μ.real {ω | |X ω - ∫ x, X x ∂μ| > b} ≤ variance X μ / b ^ 2 := by
  have h := meas_ge_le_variance_div_sq hX hb
  have hs : {ω | b < |X ω - ∫ x, X x ∂μ|} ⊆ {ω | b ≤ |X ω - ∫ x, X x ∂μ|} :=
    fun _ hx => show b ≤ _ from le_of_lt hx
  have hm := (measure_mono (μ := μ) hs).trans h
  have hf := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg b))] at hf
  exact hf

/-- The section moment estimates guarantee one section simultaneously
satisfying the mass, score and mean bounds. -/
theorem price_section_select_thresholds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {q : ℕ}
    (mass mag : Ω → ℝ) (score : Fin q → Ω → ℝ) (A η U V c : ℝ)
    (hA : 0 < A) (hη : 0 < η) (hc : 0 < c)
    (hmass : MemLp mass 2 μ) (hscore : ∀ j, MemLp (score j) 2 μ)
    (hmag : Integrable (fun x => (mag x) ^ 2) μ)
    (hmass₁ : (∫ x, mass x ∂μ) = 1) (hscore₁ : ∀ j, 2 * η ≤ ∫ x, score j x ∂μ)
    (hmass₂ : variance mass μ ≤ U)
    (hscore₂ : ∀ j, variance (score j) μ ≤ A ^ 2 * U)
    (hmag₂ : (∫ x, (mag x) ^ 2 ∂μ) ≤ V)
    (hlarge : U / (η / (8 * A)) ^ 2 + (q : ℝ) * (A ^ 2 * U / (η / 8) ^ 2)
      + V/c^2 < 1) :
    ∃ x, |mass x - 1| ≤ η / (8 * A) ∧
      (∀ j, (15 / 8) * η ≤ score j x) ∧ mag x ≤ c := by
  let κ := η / (8 * A)
  let B₀ : Set Ω := {x | κ < |mass x - 1|}
  let B₁ (j : Fin q) : Set Ω := {x | score j x < (15 / 8) * η}
  let B₂ : Set Ω := {x | c < mag x}
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hη₈ : 0 < η / 8 := by positivity
  have hb₀ : μ.real B₀ ≤ U / κ ^ 2 := by
    have h := chebyshev_real μ mass hmass κ hκ
    rw [hmass₁] at h
    exact h.trans (div_le_div_of_nonneg_right hmass₂ (sq_nonneg _))
  have hb₁ (j : Fin q) : μ.real (B₁ j) ≤ A ^ 2 * U / (η / 8) ^ 2 := by
    refine (measureReal_mono (s₂ := {x | η / 8 < |score j x - ∫ x, score j x ∂μ|})
      (fun x hx => ?_)).trans ((chebyshev_real μ (score j) (hscore j) (η / 8) hη₈).trans
        (div_le_div_of_nonneg_right (hscore₂ j) (sq_nonneg _)))
    change score j x < (15 / 8) * η at hx
    change η / 8 < |score j x - ∫ x, score j x ∂μ|
    linarith [hscore₁ j, neg_le_abs (score j x - ∫ x, score j x ∂μ)]
  have hb₂ : μ.real B₂ ≤ V/c^2 := by
    let B : Set Ω := {x | c ^ 2 ≤ (mag x) ^ 2}
    have hsub : B₂ ⊆ B := by
      intro x hx
      exact pow_le_pow_left₀ hc.le (show c ≤ mag x from le_of_lt hx) 2
    have hc₂ : 0 < c ^ 2 := sq_pos_of_pos hc
    have hI : Integrable (fun x => (mag x) ^ 2 / c ^ 2) μ := hmag.div_const _
    have h := hI.measure_le_integral (ae_of_all _ fun x => div_nonneg (sq_nonneg (mag x)) hc₂.le)
      (s := B) (fun x hx => (le_div_iff₀ hc₂).mpr (by
        change c ^ 2 ≤ (mag x) ^ 2 at hx
        simpa using hx))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => div_nonneg (sq_nonneg (mag x)) hc₂.le)),
      integral_div] at hreal
    exact (measureReal_mono hsub).trans (hreal.trans
      (div_le_div_of_nonneg_right hmag₂ (sq_nonneg _)))
  by_contra! hn
  have hu : B₀ ∪ (⋃ j, B₁ j) ∪ B₂ = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_union, mem_iUnion, B₀, B₁, B₂, Set.mem_ofPred_eq]
    by_cases h0 : |mass x - 1| ≤ κ
    · by_cases! h1 : ∀ j, (15 / 8) * η ≤ score j x
      · exact Or.inr (hn x h0 h1)
      · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl (lt_of_not_ge h0))
  have hcover := (measureReal_union_le (μ := μ) (B₀ ∪ ⋃ j, B₁ j) B₂).trans
    (add_le_add_left (measureReal_union_le (μ := μ) B₀ (⋃ j, B₁ j)) _)
  rw [hu, measureReal_def, measure_univ, ENNReal.toReal_one] at hcover
  have hsum := (measureReal_iUnion_fintype_le (μ := μ) B₁).trans (Finset.sum_le_sum fun j _ => hb₁ j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (not_le_of_gt hlarge) (hcover.trans (add_le_add (add_le_add hb₀ hsum) hb₂))

end Diffuse
