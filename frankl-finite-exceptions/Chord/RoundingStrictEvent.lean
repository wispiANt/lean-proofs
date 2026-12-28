module

public import Chord.RoundingSum

@[expose] public section

/-! At an integer quota below the total mean, a non-Bernoulli iid law
has positive probability to lie above the quota while its rounding
lies at or below it. -/

open MeasureTheory Set
open scoped unitInterval

namespace Chord

private theorem positive_round_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {D : Set ℝ} (hD : MeasurableSet D) (hD₁ : D ⊆ Iio 1) (hpos : 0 < μ D) :
    0 < (roundedTrial μ) {p | p.1 ∈ D ∧ roundOne p.1 p.2 = 0} := by
  classical
  let E : Set (ℝ × I) := {p | p.1 ∈ D ∧ roundOne p.1 p.2 = 0}
  have hE : MeasurableSet E :=
    (measurable_fst hD).inter (measurableSet_eq_fun measurable_roundOne measurable_const)
  let φ := D.indicator (fun _ => (1 : ℝ))
  let f := D.indicator (fun y => 1-y)
  have hf (y : ℝ) : f y = φ y * (1-y) := by
    by_cases h : y ∈ D <;> simp [f, φ, h]
  have heq (p : ℝ × I) : E.indicator 1 p =
      φ p.1 * (if roundOne p.1 p.2 = 0 then 1 else 0) := by
    by_cases h : p.1 ∈ D <;> by_cases hk : roundOne p.1 p.2 = 0 <;>
      simp [E, φ, Set.indicator, h, hk]
  have hP : (roundedTrial μ).real E = ∫ y, f y ∂μ := by
    rw [← integral_indicator_one hE]
    simp_rw [heq, hf]
    simpa using roundedTrial_integral hμ φ (fun z => if z = 0 then 1 else 0)
      ((integrable_const _).indicator hD)
  have hfi : Integrable f μ := by
    have hy : Integrable (fun y : ℝ => y) μ :=
      (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
        (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
    exact ((integrable_const _).sub hy).indicator hD
  have hf₀ : 0 ≤ f := fun y => by
    by_cases h : y ∈ D
    · have hy : y < 1 := hD₁ h
      simpa [f, h] using sub_nonneg.mpr hy.le
    · simp [f, h]
  have hs : D ⊆ Function.support f := by
    intro y hy
    have hp : 0 < 1-y := sub_pos.mpr (hD₁ hy)
    exact Function.mem_support.2 (by simpa [f, hy] using hp.ne')
  have hpp : 0 < (roundedTrial μ).real E := by
    rw [hP]
    exact (integral_pos_iff_support_of_nonneg hf₀ hfi).mpr (hpos.trans_le (measure_mono hs))
  exact pos_iff_ne_zero.mpr fun hz => (ne_of_gt hpp) (by change (roundedTrial μ) E = 0 at hz; simp [measureReal_def, hz])

private theorem positive_round_one_at_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : 0 < μ {1}) :
    0 < (roundedTrial μ) {p | p.1 = 1 ∧ roundOne p.1 p.2 = 1} := by
  have heq : {p : ℝ × I | p.1 = 1 ∧ roundOne p.1 p.2 = 1} =
      ({1} : Set ℝ) ×ˢ (univ : Set I) := by
    ext p
    constructor
    · rintro ⟨h, _⟩
      exact ⟨h, mem_univ _⟩
    · rintro ⟨h, _⟩
      change p.1 = 1 at h
      change p.1 = 1 ∧ roundOne p.1 p.2 = 1
      exact ⟨h, by simp [roundOne, h, p.2.property.2]⟩
  simpa [heq, roundedTrial, Measure.prod_prod, measure_univ] using hpos

theorem positive_rounding_disagreement {d k : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    (hmean : (k : ℝ) < (d : ℝ)*(∫ y, y ∂μ))
    (hk : k < d) (hnon : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    0 < (roundingMeasure d μ) {y | (k : ℝ) < unroundedSum y ∧ roundedSum y ≤ k} := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let D := Ioo (0 : ℝ) 1
  let E := Ioo ((k : ℝ)/d) 1
  have hD : 0 < μ D := by
    by_contra! h
    have hnull : μ D = 0 := le_antisymm h bot_le
    have hao := measure_eq_zero_iff_ae_notMem.mp hnull
    apply hnon
    filter_upwards [hμ, hao] with y hy hny
    change ¬ (0 < y ∧ y < 1) at hny
    rcases hy.1.eq_or_lt with he | hp
    · simp [← he]
    · have h₁ : y = 1 := le_antisymm hy.2 (le_of_not_gt (fun h => hny ⟨hp,h⟩))
      simp [h₁]
  let gate (F : Set ℝ) := {p : ℝ × I | p.1 ∈ F ∧ roundOne p.1 p.2 = 0}
  by_cases hE : 0 < μ E
  · have hp := positive_round_zero hμ measurableSet_Ioo (fun _ h => h.2) hE
    let K := Set.pi Set.univ (fun _ : Fin d => gate E)
    have hK : 0 < (roundingMeasure d μ) K := by
      change 0 < (Measure.pi (fun _ : Fin d => roundedTrial μ)) (Set.pi univ (fun _ => gate E))
      rw [Measure.pi_pi]
      exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => hp.ne')
    refine hK.trans_le (measure_mono fun y hy => ?_)
    have hy' (i : Fin d) : (y i).1 ∈ E ∧ roundOne (y i).1 (y i).2 = 0 :=
      hy i (mem_univ _)
    refine ⟨?_, ?_⟩
    · have h := Finset.sum_lt_sum_of_nonempty
        (s := (Finset.univ : Finset (Fin d)))
        (by rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩)
        (fun i _ => (hy' i).1.1)
      have heq : (∑ _i : Fin d, (k : ℝ)/d) = (k : ℝ) := by
        simp
        field_simp
      rw [heq] at h
      exact h
    · simp [roundedSum, fun i => (hy' i).2]
  · have hOne : 0 < μ {1} := by
      by_contra! hz
      have ha₁ := measure_eq_zero_iff_ae_notMem.mp (le_antisymm hz bot_le)
      have haE := measure_eq_zero_iff_ae_notMem.mp (le_antisymm (le_of_not_gt hE) bot_le)
      have hle : ∀ᵐ y ∂μ, y ≤ (k : ℝ)/d := by
        filter_upwards [hμ, ha₁, haE] with y hy hone hne
        exact le_of_not_gt (fun hh => hne ⟨hh, lt_of_le_of_ne hy.2 hone⟩)
      have hi : Integrable (fun y : ℝ => y) μ :=
        (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
          (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)
      have hin := integral_mono_ae hi (integrable_const ((k : ℝ)/d)) hle
      have hmul : (d : ℝ)*(∫ y, y ∂μ) ≤ k := by
        rw [integral_const, probReal_univ, one_smul] at hin
        simpa [mul_comm] using ((le_div_iff₀ hd).mp hin)
      exact (not_le_of_gt hmean) hmul
    let G : Set (ℝ × I) := {p | p.1 = 1 ∧ roundOne p.1 p.2 = 1}
    let F (i : Fin d) := if (i : ℕ) < k then G else gate D
    have hp0 := positive_round_zero hμ measurableSet_Ioo (fun _ h => h.2) hD
    have hp1 := positive_round_one_at_one hOne
    let K := Set.pi univ F
    have hK : 0 < (roundingMeasure d μ) K := by
      change 0 < (Measure.pi (fun _ : Fin d => roundedTrial μ)) (Set.pi univ F)
      rw [Measure.pi_pi]
      apply pos_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      by_cases hi : (i : ℕ) < k
      · simpa [F, hi] using hp1.ne'
      · rw [show F i = gate D by simp only [F, ite_eq_right hi]]
        exact hp0.ne'
    refine hK.trans_le (measure_mono fun y hy => ?_)
    have hHigh (i : Fin d) (hi : (i : ℕ) < k) :
        (y i).1 = 1 ∧ roundOne (y i).1 (y i).2 = 1 := by simpa [F, hi, G, gate] using hy i (mem_univ _)
    have hLow (i : Fin d) (hi : ¬ (i : ℕ) < k) :
        (y i).1 ∈ D ∧ roundOne (y i).1 (y i).2 = 0 := by simpa [F, hi, G, gate] using hy i (mem_univ _)
    let z (i : Fin d) : ℝ := if (i : ℕ) < k then 1 else 0
    have hcount : ∑ i, z i = (k : ℝ) := by
      simp only [z, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Fin.card_filter_val_lt, min_eq_right hk.le]
    have hR (i : Fin d) : roundOne (y i).1 (y i).2 = z i := by
      by_cases hi : (i : ℕ) < k
      · simpa [z, hi] using (hHigh i hi).2
      · simpa [z, hi] using (hLow i hi).2
    refine ⟨?_, ?_⟩
    · rw [← hcount, unroundedSum]
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : (i : ℕ) < k
        · simp [z, hi, (hHigh i hi).1]
        · simpa [z, hi] using (hLow i hi).1.1.le
      · refine ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩
        simpa [z] using (hLow ⟨k,hk⟩ (lt_irrefl k)).1.1
    · simp only [roundedSum, hR, hcount, le_refl]

end Chord
