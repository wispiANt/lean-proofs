module

public import FixedProof.Close.Interface
public import FixedProof.LastTools.Couple

@[expose] public section

/-!
# Proposition 13 in the form of `Close.Interface`

`LastTools.prefix_coupling` gives the uniform set as a function `X` of the normal vector. The joint law here is the
image of the normal law under `g ↦ (X g, g)`.
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LastClose

theorem exists_coupling {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1 / 2) : ∃ C : ℝ, Coupling p₀ C := by
  obtain ⟨C, hC, h⟩ := LastTools.prefix_coupling h0
  refine ⟨C, h0, h1, hC, fun n d _ hd hp hq => ?_⟩
  obtain ⟨X, hm, hcard, huni, herr⟩ := h n d hd hp hq
  have hX : Measurable X := measurable_to_countable' fun D => hm D
  have hf : Measurable fun g : Eucl n => (X g, g) := hX.prodMk measurable_id
  refine ⟨(stdGaussian (Eucl n)).map fun g => (X g, g), (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance,
    fun S => ?_, fun B hB => ?_, fun x hx => ?_⟩
  · have hS : MeasurableSet {ω : Finset (Fin n) × Eucl n | ω.1 = S} :=
      measurable_fst (measurableSet_singleton S)
    rw [map_measureReal_apply hf hS]
    split_ifs with hc
    · rw [← one_div]; exact huni S hc
    · have : (fun g => (X g, g)) ⁻¹' {ω : Finset (Fin n) × Eucl n | ω.1 = S} = ∅ := by
        ext g
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro rfl; exact hc (hcard g)
      rw [this, measureReal_empty]
  · exact map_measureReal_apply hf (measurable_snd hB)
  · refine le_trans ?_ (herr x hx)
    have hmeas : MeasurableSet {ω : Finset (Fin n) × Eucl n | ∃ j : ℕ, j ≤ n ∧
        C * (x + Real.log (2 + min (j : ℝ) ((n : ℝ) - j))) <
          |((ω.1 ∩ Last.inside n j).card : ℝ) - (d : ℝ) / n * j -
            √((d : ℝ) / n * (1 - (d : ℝ) / n)) * ⟪prefVec n j, ω.2⟫|} := by
      have : {ω : Finset (Fin n) × Eucl n | ∃ j : ℕ, j ≤ n ∧
        C * (x + Real.log (2 + min (j : ℝ) ((n : ℝ) - j))) <
          |((ω.1 ∩ Last.inside n j).card : ℝ) - (d : ℝ) / n * j -
            √((d : ℝ) / n * (1 - (d : ℝ) / n)) * ⟪prefVec n j, ω.2⟫|} =
          ⋃ j : ℕ, ⋃ _ : j ≤ n, {ω : Finset (Fin n) × Eucl n |
        C * (x + Real.log (2 + min (j : ℝ) ((n : ℝ) - j))) <
          |((ω.1 ∩ Last.inside n j).card : ℝ) - (d : ℝ) / n * j -
            √((d : ℝ) / n * (1 - (d : ℝ) / n)) * ⟪prefVec n j, ω.2⟫|} := by
        ext ω; simp
      rw [this]
      refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ?_
      have h1 : Measurable fun ω : Finset (Fin n) × Eucl n => ((ω.1 ∩ Last.inside n j).card : ℝ) :=
        (measurable_of_countable fun S : Finset (Fin n) => ((S ∩ Last.inside n j).card : ℝ)).comp measurable_fst
      have h2 : Measurable fun ω : Finset (Fin n) × Eucl n => ⟪prefVec n j, ω.2⟫ :=
        (continuous_const.inner continuous_id).measurable.comp measurable_snd
      exact continuous_abs.measurable.comp ((h1.sub_const _).sub (h2.const_mul _))
    rw [map_measureReal_apply hf hmeas]
    refine measureReal_mono ?_
    rintro g ⟨j, hj, hg⟩ hall
    have h2 := hall j hj
    have e1 : ((X g ∩ Last.inside n j).card) = ((X g).filter fun i => i.1 < j).card := by
      congr 1; ext i; simp [Last.inside]
    have e2 : ⟪prefVec n j, g⟫ = ∑ i, LastTools.prefV n j i * g i := inner_eucl _ _
    have e3 : ((2 + min j (n - j) : ℕ) : ℝ) = 2 + min (j : ℝ) ((n : ℝ) - j) := by
      push_cast [Nat.cast_sub hj]; rfl
    rw [e3] at h2
    change C * _ < |((X g ∩ Last.inside n j).card : ℝ) - _ - _ * ⟪prefVec n j, g⟫| at hg
    rw [e1, e2] at hg
    exact absurd h2 (not_le.2 hg)

end LastClose
