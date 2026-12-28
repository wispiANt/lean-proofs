module

public import Joined.SamplingTails
public import Joined.SparseSplitMass

@[expose] public section

open Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory LastTools

namespace Diffuse

private theorem uniform_slice_real_event {α : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [DiscreteMeasurableSpace (Finset α)]
    (S : Finset α) (k : ℕ) (P : Finset α → Prop) :
    (uniformOfFinset (S.powersetCard k)).real {X | P X} = sprob S k P := by
  classical
  rw [measureReal_def, uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, sprob, smean_eq, Finset.sum_boole]
  simp only [Set.mem_ofPred_eq, Finset.card_powersetCard]

/-- The square-root innovation of a child count has the uniform
sub-Gaussian tail required by the conditional recursion. -/
theorem split_count_sqrt_tail {α : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [DiscreteMeasurableSpace (Finset α)]
    (S L : Finset α) (hL : L ⊆ S) {k : ℕ} (hk : k ≤ S.card)
    (x : ℝ) (hx : 0 ≤ x) :
    ((uniformOfFinset (S.powersetCard k)).map (fun X => (X ∩ L).card)).real
      {y | x ≤ |Real.sqrt (y : ℝ) - Real.sqrt ((k : ℝ) * L.card / S.card)|} ≤
      2 * Real.exp (-(x ^ 2 / 2)) := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    ← measureReal_def]
  change (uniformOfFinset (S.powersetCard k)).real
    {X | x ≤ |Real.sqrt ((X ∩ L).card : ℝ) - Real.sqrt ((k : ℝ) * L.card / S.card)|} ≤ _
  rw [uniform_slice_real_event]
  exact WindowSlices.hypergeom_sqrt_tail hL hk hx

/-- The total mass beyond a fixed relative distance from the split mean
is exponentially small in the parent count, uniformly in the sampling rate. -/
theorem split_count_outer_tail {α : Type*} [DecidableEq α]
    [MeasurableSpace (Finset α)] [DiscreteMeasurableSpace (Finset α)]
    (S L : Finset α) (hL : L ⊆ S) {k : ℕ} (hk : k ≤ S.card)
    (c : ℝ) (hc : 0 ≤ c) :
    ((uniformOfFinset (S.powersetCard k)).map (fun X => (X ∩ L).card)).real
      {y | c * k ≤ |(y : ℝ) - (k : ℝ) * L.card / S.card|} ≤
      2 * Real.exp (-(c ^ 2 * k / 8)) := by
  let μ := (k : ℝ) * L.card / S.card
  let t := c * Real.sqrt k / 2
  have hk₀ : (0 : ℝ) ≤ k := by positivity
  have hμ₀ : 0 ≤ μ := by dsimp [μ]; positivity
  have hμk : μ ≤ k := by
    by_cases hS : (S.card : ℝ) = 0
    · simp [μ, hS]
    · apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hS))).mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hL) hk₀
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    ← measureReal_def]
  change (uniformOfFinset (S.powersetCard k)).real
    {X | c * k ≤ |((X ∩ L).card : ℝ) - μ|} ≤ _
  rw [uniform_slice_real_event]
  by_cases hkz : k = 0
  · subst k
    simpa using (sprob_le_one hk (fun X => c * 0 ≤ |((X ∩ L).card : ℝ) - μ|)).trans
      (by norm_num : (1 : ℝ) ≤ 2 * Real.exp (-(c ^ 2 * 0 / 8)))
  have hsq := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hkz : (0 : ℝ) < k)
  have htail := WindowSlices.hypergeom_sqrt_tail hL hk (show 0 ≤ t by dsimp [t]; positivity)
  have hexp : t ^ 2 / 2 = c ^ 2 * k / 8 := by
    dsimp [t]
    rw [div_pow, mul_pow, Real.sq_sqrt hk₀]
    ring
  rw [← hexp]
  refine (sprob_mono (Q := fun X => t ≤ |Real.sqrt ((X ∩ L).card : ℝ) - Real.sqrt μ|) ?_).trans htail
  intro X _ hX hy
  let y := (X ∩ L).card
  have hyk : y ≤ k := hX ▸ card_le_card inter_subset_left
  change c * k ≤ |(y : ℝ) - μ| at hy
  change t ≤ |Real.sqrt (y : ℝ) - Real.sqrt μ|
  have he : |(y : ℝ) - μ| =
      |Real.sqrt (y : ℝ) - Real.sqrt μ| * (Real.sqrt y + Real.sqrt μ) := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt hμ₀, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) y)]
  have hsum : Real.sqrt y + Real.sqrt μ ≤ 2 * Real.sqrt k := by
    linarith [Real.sqrt_le_sqrt hμk, Real.sqrt_le_sqrt
      (by exact_mod_cast hyk : (y : ℝ) ≤ k)]
  have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (Real.sqrt (y : ℝ) - Real.sqrt μ))
  rw [← he] at h
  apply (le_of_mul_le_mul_right _ (show 0 < 2 * Real.sqrt k by positivity))
  have ht : t * (2 * Real.sqrt k) = c * k := by
    dsimp [t]
    nlinarith [congrArg (c * ·) (Real.sq_sqrt hk₀)]
  exact ht ▸ hy.trans h

end Diffuse
