module

public import Chord.Perturbation
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! A nonconstant, non-Bernoulli law gives positive probability to
an ordered pair of distinct points separated by less than one. -/

open MeasureTheory Set

namespace Chord

theorem positive_short_ordered_pair (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hnon : ¬ ∀ᵐ y ∂μ, y = m)
    (hnotBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    0 < (μ.prod μ) {p | p.2 < p.1 ∧ p.1-p.2 < 1} := by
  have hi : Integrable (fun y : ℝ => y) μ :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hμ.mono fun _ hy => hy.1) (hμ.mono fun _ hy => hy.2)
  let I := Icc (0 : ℝ) 1
  let J := Ioo (0 : ℝ) 1
  let L := I ∩ Iio m
  let H := I ∩ Ioi m
  have hL : 0 < μ L := by
    by_contra! hz
    have h := measure_eq_zero_iff_ae_notMem.mp (le_antisymm hz bot_le)
    obtain ⟨⟨z, hz', hzlt⟩, _⟩ :=
      contact_points_across_mean μ (C := {z | z ∈ I ∧ z ∉ L}) (hμ.and h) hi hm hnon
    exact hz'.2 ⟨hz'.1, hzlt⟩
  have hH : 0 < μ H := by
    by_contra! hz
    have h := measure_eq_zero_iff_ae_notMem.mp (le_antisymm hz bot_le)
    obtain ⟨_, ⟨z, hz', hzlt⟩⟩ :=
      contact_points_across_mean μ (C := {z | z ∈ I ∧ z ∉ H}) (hμ.and h) hi hm hnon
    exact hz'.2 ⟨hz'.1, hzlt⟩
  have hJ : 0 < μ J := by
    by_contra! hz
    have h := measure_eq_zero_iff_ae_notMem.mp (le_antisymm hz bot_le)
    apply hnotBern
    filter_upwards [hμ, h] with y hy hj
    change ¬ (0 < y ∧ y < 1) at hj
    suffices h' : y = 0 ∨ y = 1 by simpa only [mem_insert_iff, mem_singleton_iff] using h'
    by_cases h₀ : y = 0
    · exact Or.inl h₀
    · right
      have hpos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm h₀)
      exact le_antisymm hy.2 (le_of_not_gt (fun hlt => hj ⟨hpos,hlt⟩))
  let X := J ∩ Iic m
  let Y := J ∩ Ioi m
  by_cases hX : 0 < μ X
  · have hp : 0 < (μ.prod μ) (H ×ˢ X) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos hH.ne' hX.ne'
    refine hp.trans_le (measure_mono fun q hq => ?_)
    obtain ⟨hq₁, hq₂⟩ := hq
    change q.2 < q.1 ∧ q.1-q.2 < 1
    exact ⟨lt_of_le_of_lt hq₂.2 hq₁.2, by linarith only [hq₁.1.2, hq₂.1.1]⟩
  · have hY : 0 < μ Y := by
      have he : J = X ∪ Y := by
        ext y
        simp only [X, Y, mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
        grind
      have hh := measure_union_le (μ := μ) X Y
      rw [← he, le_antisymm (le_of_not_gt hX) bot_le, zero_add] at hh
      exact hJ.trans_le hh
    have hp : 0 < (μ.prod μ) (Y ×ˢ L) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos hY.ne' hL.ne'
    refine hp.trans_le (measure_mono fun q hq => ?_)
    obtain ⟨hq₁, hq₂⟩ := hq
    change q.2 < q.1 ∧ q.1-q.2 < 1
    exact ⟨lt_trans hq₂.2 hq₁.2, by linarith only [hq₁.1.2, hq₂.1.1]⟩

end Chord
