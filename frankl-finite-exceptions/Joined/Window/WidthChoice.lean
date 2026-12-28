module

public import Joined.Window.Basic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window

/-- The finite penalized minimization used for the width in §22.2.
The feasible set represents the outer radius. The first two conclusions
confine the minimizer to the inner radius, and the third bounds the cost
of every further move inside the feasible set. -/
theorem penalized_width_minimum (S : Finset ℕ) {K₀ : ℕ} (hK₀ : K₀ ∈ S)
    (s : ℕ → ℝ) (hs : ∀ K ∈ S, 0 ≤ s K) {D : ℝ} (hD : 0 < D) :
    ∃ K ∈ S, s K ≤ s K₀ ∧ |(K : ℝ) - K₀| ≤ D * s K₀ ∧
      ∀ K' ∈ S, s K ≤ s K' + |(K' : ℝ) - K| / D := by
  let f (K : ℕ) : ℝ := s K + |(K : ℝ) - K₀| / D
  obtain ⟨K, hK, hmin⟩ := exists_min_image S f ⟨K₀, hK₀⟩
  have hc := hmin K₀ hK₀
  have hc' : s K + |(K : ℝ) - K₀| / D ≤ s K₀ := by simpa [f] using hc
  have hinner : |(K : ℝ) - K₀| / D ≤ s K₀ := by linarith [hs K hK]
  refine ⟨K, hK, ?_, by simpa [mul_comm] using (div_le_iff₀ hD).mp hinner, ?_⟩
  · linarith [div_nonneg (abs_nonneg ((K : ℝ) - K₀)) hD.le]
  · intro K' hK'
    have hcost := hmin K' hK'
    change s K + |(K : ℝ) - K₀| / D ≤ s K' + |(K' : ℝ) - K₀| / D at hcost
    have htri : |(K' : ℝ) - K₀| / D ≤ (|(K' : ℝ) - K| + |(K : ℝ) - K₀|) / D :=
      div_le_div_of_nonneg_right (abs_sub_le _ _ _) hD.le
    rw [add_div] at htri
    linarith


theorem reject_eq_zero_above {a : Parameters} (b : Split a) (D : Family a.n)
    {l : ℕ} (h : b.K < l) : b.reject D l = 0 := by
  have hempty : b.rank (- (l : ℤ)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hX
    have hx := (mem_filter.mp hX).2
    change (prefixCount b.m X : ℤ) - b.K = -(l : ℤ) at hx
    omega
  simp [Split.reject, hempty]

theorem transition_spec {a : Parameters} (b : Split a) (D : Family a.n)
    {δ₀ : ℝ} (hδ : 0 ≤ δ₀) :
    1 ≤ b.transition D δ₀ ∧ b.reject D (b.transition D δ₀) ≤ δ₀ ∧
      ∀ l : ℕ, 1 ≤ l → l < b.transition D δ₀ → δ₀ < b.reject D l := by
  have hP : ({l : ℕ | 1 ≤ l ∧ b.reject D l ≤ δ₀} : Set ℕ).Nonempty := by
    refine ⟨b.K + 1, Nat.succ_pos _, ?_⟩
    simpa [reject_eq_zero_above b D (Nat.lt_succ_self b.K)] using hδ
  have hs := Nat.sInf_mem hP
  refine ⟨hs.1, hs.2, fun l hl hls => lt_of_not_ge fun he => ?_⟩
  exact (not_le_of_gt hls) (Nat.sInf_le (s := {l | 1 ≤ l ∧ b.reject D l ≤ δ₀}) ⟨hl, he⟩)


/-- A collection of distinct negative ranks charges disjoint portions of the
symmetric difference from the block. This is the counting step before §22.2. -/
theorem sum_missing_rank_mass (a : Parameters) (K : ℕ) (D : Family a.n) (L : Finset ℕ) :
    let b := Split.pure a K
    (∑ l ∈ L, b.W (-(l : ℤ)) * b.reject D l) ≤
      (relDistance D (block a K) : ℝ) / (slice a.n a.d).card := by
  let b := Split.pure a K
  let miss (l : ℕ) := b.rank (-(l : ℤ)) \ D
  have hMass (l : ℕ) :
      b.W (-(l : ℤ)) * b.reject D l = ((miss l).card : ℝ) / (slice a.n a.d).card := by
    by_cases h : (b.rank (-(l : ℤ))).card = 0
    · have he := Finset.card_eq_zero.mp h
      simp [Split.W, he, miss]
    · unfold Split.W Split.reject
      change (((b.rank (-(l : ℤ))).card : ℝ) / (slice a.n a.d).card) *
        ((miss l).card / ((b.rank (-(l : ℤ))).card : ℝ)) =
          (miss l).card / (slice a.n a.d).card
      by_cases hS : (slice a.n a.d).card = 0
      · simp [hS]
      · have hR : ((b.rank (-(l : ℤ))).card : ℝ) ≠ 0 := by exact_mod_cast h
        have hS' : ((slice a.n a.d).card : ℝ) ≠ 0 := by exact_mod_cast hS
        field_simp
  have hD : (L : Set ℕ).PairwiseDisjoint miss := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun X hXi hXj => ?_
    have h1 := (mem_filter.mp (mem_sdiff.mp hXi).1).2
    have h2 := (mem_filter.mp (mem_sdiff.mp hXj).1).2
    have he := h1.symm.trans h2
    exact hij (by omega)
  have hSub : L.biUnion miss ⊆ (D \ block a K) ∪ (block a K \ D) := by
    intro X hX
    obtain ⟨l, _, hXl⟩ := mem_biUnion.mp hX
    obtain ⟨hr, hn⟩ := mem_sdiff.mp hXl
    obtain ⟨hs, ho⟩ := mem_filter.mp hr
    change (prefixCount (width a K) X : ℤ) - K = -(l : ℤ) at ho
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_block.mpr ⟨mem_slice.mp hs, by omega⟩, hn⟩)
  change (∑ l ∈ L, b.W (-(l : ℤ)) * b.reject D l) ≤ _
  simp only [hMass, ← sum_div, ← Nat.cast_sum, ← card_biUnion hD]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hSub) (Nat.cast_nonneg _)

end Window
