module

public import Joined.ClippedCutoff

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- If passing on full orders is described by a cutoff, the frozen
order with the same passing bits in its feasible interval records the
full cutoff truncated above, or the sentinel on complete failure. -/
theorem frozen_cutoff_restriction (lo hi T : ℤ) (_hlo : lo ≤ hi)
    (pass : ℤ → Prop) (hPass : ∀ i ∈ Icc lo hi, pass i ↔ i ≤ T) :
    clippedCutoff (lo-1) hi pass = max (lo-1) (min T hi) := by
  classical
  let W := insert (lo-1) ((Ioc (lo-1) hi).filter pass)
  have hn : W.Nonempty := ⟨lo-1,mem_insert_self _ _⟩
  change W.max' hn = max (lo-1) (min T hi)
  apply le_antisymm
  · have hmem := max'_mem W hn
    rcases mem_insert.mp hmem with h | h
    · rw [h]; exact le_max_left _ _
    · obtain ⟨hI,hP⟩ := mem_filter.mp h
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hI
      have hT := (hPass _ (mem_Icc.mpr ⟨by omega,hu⟩)).mp hP
      exact (le_min hT hu).trans (le_max_right _ _)
  · apply max_le (le_max' W (lo-1) (mem_insert_self _ _))
    by_cases h : lo ≤ min T hi
    · apply le_max' W
      apply mem_insert_of_mem
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,min_le_right _ _⟩,
        (hPass _ (mem_Icc.mpr ⟨h,min_le_right _ _⟩)).mpr (min_le_left _ _)⟩
    · exact (show min T hi ≤ lo-1 by omega).trans (le_max' W (lo-1) (mem_insert_self _ _))

/-- Deterministic survival equivalence before averaging frozen
orders. The second test is needed only if the first cutoff lies
within the feasible interval rather than above it. -/
theorem frozen_pair_survival_criterion (low high z X Y : ℤ)
    (hz₁ : 2*low ≤ z) (hz₂ : z ≤ 2*high)
    (hY₁ : low ≤ Y) (hY₂ : Y ≤ high)
    (pass second : ℤ → Prop)
    (hPass : ∀ i ∈ Icc (max low (z-high)) (min high (z-low)), pass i ↔ i ≤ X)
    (hSecond : ∀ i ∈ Icc (max low (z-high)) (min high (z-low)), i = X → (second i ↔ z-i ≤ Y))
    (hX₀ : low ≤ X) (hX : X ≤ high) :
    let lo := max low (z-high)
    let hi := min high (z-low)
    let stop := clippedCutoff (lo-1) hi pass
    z ≤ X+Y ↔ lo ≤ stop ∧ (z-stop ≤ low ∨ second stop) := by
  intro lo hi stop
  have hLH : lo ≤ hi := by dsimp only [lo,hi]; omega
  have hStop : stop = max (lo-1) (min X hi) := frozen_cutoff_restriction lo hi X hLH pass hPass
  by_cases h : X < lo
  · have hn : ¬ z ≤ X+Y := by dsimp only [lo] at h; omega
    rw [hStop]
    have he : max (lo-1) (min X hi) = lo-1 := by omega
    rw [he]
    exact iff_of_false hn (by omega)
  · have hXlo : lo ≤ X := le_of_not_gt h
    rw [hStop]
    have he : max (lo-1) (min X hi) = min X hi :=
      max_eq_right ((by omega : lo-1 ≤ lo).trans (le_min hXlo hLH))
    rw [he]
    by_cases hX₁ : X ≤ hi
    · rw [min_eq_left hX₁]
      have H := hSecond X (mem_Icc.mpr ⟨hXlo,hX₁⟩) rfl
      rw [H]
      constructor
      · intro hz
        exact ⟨hXlo,Or.inr (by omega)⟩
      · rintro ⟨_,hZ | hZ⟩ <;> omega
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hX₁))]
      have hxHi : hi < X := lt_of_not_ge hX₁
      have he' : hi = z-low := by dsimp only [hi] at hxHi ⊢; omega
      have hs : z-hi ≤ low := by rw [he']; omega
      have ht : z ≤ X+Y := by rw [he'] at hxHi; omega
      exact iff_of_true ht ⟨hLH,Or.inl hs⟩

/-- The repaired frozen trial integrates a pass indicator with two
independent private choices and therefore gives a probability. -/
theorem frozen_aggregate_trial_probability {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (z : ℤ) (A : Row a.n) :
    aggregateTrialPass f z A ∈ Set.Icc 0 1 := by
  classical
  unfold aggregateTrialPass
  rw [Window.expectation,← expect_eq_sum_div_card]
  constructor
  · exact expect_nonneg fun o _ => sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (hf.1 u) (hf.1 v)) (by split_ifs <;> norm_num)
  · have hU : (univ : Finset (AggregateOrders (initialSegment a.n b.m) A)).Nonempty := univ_nonempty
    rw [← expect_const hU (1 : ℝ)]
    apply expect_le_expect
    intro o _
    have hSum : (∑ u, ∑ v, f.weight u * f.weight v) = 1 := by
      simp only [← mul_sum,hf.2.1,mul_one]
    refine (sum_le_sum (fun u _ => sum_le_sum (fun v _ => ?_))).trans_eq hSum
    apply mul_le_of_le_one_right (mul_nonneg (hf.1 u) (hf.1 v))
    split_ifs <;> norm_num

end WindowRanks
