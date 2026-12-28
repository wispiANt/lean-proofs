module

public import Joined.BridgeBisectionLaw
public import Joined.SplitTails

@[expose] public section

/-! Total mass of the core of the actual hypergeometric split law. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Diffuse

theorem split_count_total_mass {l h s : ℕ} (hh : h ≤ l) :
    (splitCountLaw l h s).real (↑(range (h+1)) : Set ℕ) = 1 := by
  have hpre : (slice l h).filter (fun X => countPrefix X s ∈ range (h+1)) = slice l h := by
    refine filter_true_of_mem (fun X hX => mem_range.mpr (Nat.lt_succ_of_le ?_))
    rw [← (mem_powersetCard.mp hX).2]
    exact card_le_card (filter_subset _ _)
  rw [splitCountLaw, measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.uniformOfFinset_apply]
  simp only [Set.mem_preimage, Finset.mem_coe]
  change ((↑((slice l h).filter (fun X => countPrefix X s ∈ range (h+1))).card : ℝ≥0∞) /
    (↑(slice l h).card : ℝ≥0∞)).toReal = 1
  rw [hpre, ENNReal.div_self, ENNReal.toReal_one]
  · exact_mod_cast (show (slice l h).card ≠ 0 by simp [slice, (Nat.choose_pos hh).ne'])
  · exact ENNReal.natCast_ne_top _

theorem split_count_law_outer_tail {l h s : ℕ} (hh : h ≤ l) (hs : s ≤ l) (c : ℝ) (hc : 0 ≤ c) :
    (splitCountLaw l h s).real
      {y | c*h ≤ |(y : ℝ) - (h : ℝ)*s/l|} ≤ 2*Real.exp (-(c^2*h/8)) := by
  let S : Finset (Fin l) := univ
  let L := S.filter (fun i => i.val < s)
  have hL : L.card = s := by
    have he : L = (univ : Finset (Fin s)).map (Fin.castLEEmb hs) := by
      ext i
      simp only [L, S, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hi
        exact ⟨⟨i.val,hi⟩, Fin.ext rfl⟩
      · rintro ⟨x,rfl⟩
        exact x.isLt
    rw [he, card_map, card_univ, Fintype.card_fin]
  have hS : S.card = l := by simp [S]
  have hN (X : Finset (Fin l)) : (X ∩ L).card = countPrefix X s := by
    congr 1
    ext i
    simp [L,S]
  have ht := split_count_outer_tail S L (filter_subset _ _) (hS ▸ hh) c hc
  simp only [hL,hS,hN] at ht
  exact ht

theorem split_count_core_probability {l h s : ℕ} (hh : h ≤ l) (hs : s ≤ l) (c : ℝ) (hc : 0 ≤ c) :
    let C := (range (h+1)).filter (fun y : ℕ => |(y : ℝ)-(h : ℝ)*s/l| < c*h)
    1 - 2*Real.exp (-(c^2*h/8)) ≤ (∑ y ∈ C, splitAtom l s h y) ∧
      (∑ y ∈ C, splitAtom l s h y) ≤ 1 := by
  intro C
  let μ := splitCountLaw l h s
  let t := (range (h+1)).filter (fun y : ℕ => c*h ≤ |(y : ℝ)-(h : ℝ)*s/l|)
  have : IsProbabilityMeasure μ := split_count_law_prob hh _
  have he : (∑ y ∈ C, splitAtom l s h y) = μ.real C := by
    simp_rw [← split_count_law_atom hs]
    exact sum_measureReal_singleton C
  rw [he]
  have hU : (↑C : Set ℕ) ∪ (↑t : Set ℕ) = ↑(range (h+1)) := by
    ext y
    simp only [C,t,Finset.mem_coe,mem_filter,Set.mem_union]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hy
      rcases lt_or_ge |(y : ℝ)-(h : ℝ)*s/l| (c*h) with h'|h'
      · exact Or.inl ⟨hy,h'⟩
      · exact Or.inr ⟨hy,h'⟩
  have hd : Disjoint (↑C : Set ℕ) (↑t : Set ℕ) := by
    refine Set.disjoint_left.mpr (fun y hy hz => ?_)
    exact not_lt_of_ge (mem_filter.mp hz).2 (mem_filter.mp hy).2
  have hsum : μ.real C + μ.real t = 1 := by
    rw [← measureReal_union hd MeasurableSet.of_discrete, hU]
    exact split_count_total_mass hh
  have ht := split_count_law_outer_tail hh hs c hc
  have hle : μ.real t ≤ 2*Real.exp (-(c^2*h/8)) :=
    (measureReal_mono (fun y hy => (mem_filter.mp hy).2)).trans ht
  exact ⟨by linarith, by linarith [measureReal_nonneg (μ := μ) (s := (↑t : Set ℕ))]⟩

end Diffuse
