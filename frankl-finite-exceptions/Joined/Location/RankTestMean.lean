module

public import Joined.Location.RankDisintegration

@[expose] public section

namespace Window.Location

open Finset

noncomputable def rankTestMean {a : Parameters} (b : Split a) (g : Test a.n) (j : ℤ) : ℝ :=
  expectation (b.rank j) g

/-- Disintegration through the conditional rank means also holds on
empty ranks, whose weight vanishes. -/
theorem rank_test_mean_total {a : Parameters} (b : Split a) (g : Test a.n) (S : Finset ℤ)
    (hS : ∀ X ∈ slice a.n a.d, b.offset X ∈ S) :
    ∑ j ∈ S, b.W j*rankTestMean b g j = expectation (slice a.n a.d) g := by
  have he (j : ℤ) :
      b.W j*rankTestMean b g j = (∑ X ∈ b.rank j, g X)/((slice a.n a.d).card:ℝ) := by
    by_cases h : (b.rank j).card = 0
    · have hz : b.rank j = ∅ := card_eq_zero.mp h
      simp [Split.W,rankTestMean,expectation,hz]
    · have hz : ((b.rank j).card:ℝ) ≠ 0 := by exact_mod_cast h
      unfold Split.W rankTestMean expectation
      field_simp
  simp_rw [he,← sum_div,expectation]
  congr 1
  exact sum_fiberwise_of_maps_to hS g

theorem rank_test_mean_range {a : Parameters} (b : Split a) (g : Test a.n) (j : ℤ)
    (hg : ∀ X ∈ slice a.n a.d, g X ∈ Set.Icc (0:ℝ) 1) :
    rankTestMean b g j ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : (b.rank j).card = 0
  · simp [rankTestMean,expectation,h]
  · have hN : (0:ℝ) < (b.rank j).card := by exact_mod_cast Nat.pos_of_ne_zero h
    unfold rankTestMean expectation
    exact ⟨div_nonneg (sum_nonneg fun X hX => (hg X (mem_filter.mp hX).1).1) hN.le,
      (div_le_one hN).2 ((sum_le_sum fun X hX => (hg X (mem_filter.mp hX).1).2).trans_eq (by simp [Split.rank]))⟩

/-- Block domination gives the signed rank comparison used before
reweighting to the auxiliary width. -/
theorem block_dominance_rank_mean {a : Parameters} (K : ℕ) (D : Family a.n)
    (hD : DominatesBlocks a D) (hm : width a K ≤ a.n) (hDcard : ∀ X ∈ D, X.card = a.d)
    (S : Finset ℤ) (hS : ∀ X ∈ slice a.n a.d, (Split.pure a K).offset X ∈ S) :
    let b := Split.pure a K
    0 ≤ ∑ j ∈ S, b.W j*(rankTestMean b (familyTest D) j-(if j ≤ 0 then 1 else 0)) := by
  intro b
  simp only [mul_sub,sum_sub_distrib,rank_test_mean_total b _ S hS,rank_weighted_sum b S hS]
  apply sub_nonneg.mpr
  unfold expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he (X : Row a.n) (hX : X ∈ slice a.n a.d) :
      (b.offset X ≤ 0) ↔ X ∈ block a K := by
    rw [mem_block]
    have hd := mem_slice.mp hX
    change (prefixCount (width a K) X:ℤ) - K ≤ 0 ↔ X.card = a.d ∧ _
    omega
  have h₁ : (∑ X ∈ slice a.n a.d, if b.offset X ≤ 0 then (1:ℝ) else 0) = (block a K).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 1
    apply congrArg Finset.card
    ext X
    simp only [mem_filter]
    constructor
    · exact fun h => (he X h.1).mp h.2
    · intro h
      have hX := mem_slice.mpr (mem_block.mp h).1
      exact ⟨hX,(he X hX).mpr h⟩
  have h₂ : (∑ X ∈ slice a.n a.d, familyTest D X) = (D.card:ℝ) := by
    unfold familyTest
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 1
    apply congrArg Finset.card
    ext X
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨mem_slice.mpr (hDcard X h),h⟩⟩
  rw [h₁,h₂]
  exact_mod_cast hD K hm

end Window.Location
