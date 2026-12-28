module

public import Joined.Location.CentralRankBand
public import Joined.Location.PrecisionTransferSupport
public import Joined.Location.RankTestMean

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

/-- Conditional joint laws become a single finite weighted law by
taking their disjoint union over the central offsets. -/
theorem precision_mixture_sum {α : Type*} [DecidableEq α] (J : Finset ℤ)
    (R : ℤ → Finset α) (W : ℤ → ℝ) (F : ℤ → α → ℝ) :
    (∑ p ∈ J.sigma R, (W p.1/((R p.1).card:ℝ))*F p.1 p.2) =
      ∑ j ∈ J, W j*expectation (R j) (F j) := by
  rw [sum_sigma]
  apply sum_congr rfl
  intro j _
  change (∑ x ∈ R j, (W j / ((R j).card:ℝ))*F j x) = _
  rw [← mul_sum,div_mul_eq_mul_div,expectation,mul_div_assoc]

theorem precision_rank_mean_nonneg {a : Parameters} (b : Split a)
    (F : Test a.n) (hF : ∀ X ∈ slice a.n a.d, 0 ≤ F X) (j : ℤ) :
    0 ≤ rankTestMean b F j := by
  unfold rankTestMean expectation
  exact div_nonneg (sum_nonneg fun X hX => hF X (mem_filter.mp hX).1) (Nat.cast_nonneg _)

theorem precision_central_mean_le_total {a : Parameters} (b : Split a) (J : Finset ℤ)
    (F : Test a.n) (hF : ∀ X ∈ slice a.n a.d, 0 ≤ F X) :
    (∑ j ∈ J,b.W j*rankTestMean b F j) ≤ expectation (slice a.n a.d) F := by
  classical
  let S := rankSupport b ∪ J
  have h := rank_test_mean_total b F S (fun X hX => mem_union_left _ (rank_offset_mem_support b X hX))
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun j _ _ =>
    mul_nonneg (by unfold Split.W; positivity) (precision_rank_mean_nonneg b F hF j))

theorem precision_central_weight_le_one {a : Parameters} (b : Split a) (J : Finset ℤ)
    (hd : a.d ≤ a.n) : (∑ j ∈ J,b.W j) ≤ 1 := by
  classical
  let S := rankSupport b ∪ J
  have h := rank_weight_sum b S (fun X hX => mem_union_left _ (rank_offset_mem_support b X hX)) hd
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun j _ _ => by unfold Split.W; positivity)

/-- A bounded nonnegative test is controlled by its central
conditional means under comparable rank weights and the original tail. -/
theorem precision_central_reweight {a a' : Parameters} (b : Split a) (b' : Split a') (J : Finset ℤ)
    (F : Test a.n) (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hF : ∀ X ∈ slice a.n a.d, F X ∈ Set.Icc (0:ℝ) A)
    (hW : ∀ j ∈ J,b.W j ≤ L*b'.W j) :
    expectation (slice a.n a.d) F ≤
      L*(∑ j ∈ J,b'.W j*rankTestMean b F j)+
        A*expectation (slice a.n a.d) (fun X => if b.offset X ∈ J then 0 else 1) := by
  classical
  let S := rankSupport b ∪ J
  have hS (X : Row a.n) (hX : X ∈ slice a.n a.d) : b.offset X ∈ S :=
    mem_union_left _ (rank_offset_mem_support b X hX)
  have hS' : J ⊆ S := subset_union_right
  let T (X : Row a.n) : ℝ := if b.offset X ∈ J then 0 else 1
  have hT (j : ℤ) (hj : j ∈ S \ J) : b.W j*rankTestMean b F j ≤ A*(b.W j*rankTestMean b T j) := by
    rw [mul_comm A,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by unfold Split.W; positivity)
    unfold rankTestMean expectation
    rw [mul_comm _ A,← mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro X hX
    have hX' := mem_filter.mp hX
    rw [show T X = 1 by unfold T; rw [hX'.2,ite_eq_right (mem_sdiff.mp hj).2],mul_one]
    exact (hF X hX'.1).2
  have hCT : (∑ j ∈ S \ J,b.W j*rankTestMean b T j) ≤ expectation (slice a.n a.d) T :=
    precision_central_mean_le_total b (S \ J) T (by intro X _; unfold T; split <;> norm_num)
  rw [← rank_test_mean_total b F S hS,← sum_sdiff hS']
  refine (add_le_add ?_ ?_).trans (le_of_eq (add_comm _ _))
  · exact (sum_le_sum hT).trans (by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hCT hA)
  · rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hW j hj) (precision_rank_mean_nonneg b F (fun X hX => (hF X hX).1) j)

theorem precision_tail_test_eq {a : Parameters} (b : Split a) (J : ℝ) (hJ : 0 ≤ J) :
    expectation (slice a.n a.d) (fun X => if b.offset X ∈ rankBand ⌊J⌋₊ then 0 else 1) =
      sprob (univ : Row a.n) a.d (fun X => (J:ℝ) < |(prefixCount b.m X:ℝ)-b.K|) := by
  classical
  have he (X : Row a.n) : b.offset X ∈ rankBand ⌊J⌋₊ ↔ |(prefixCount b.m X:ℝ)-b.K| ≤ J := by
    have hj := rank_cast_abs_floor hJ (b.offset X)
    exact hj.trans (by unfold Split.offset; push_cast; rfl)
  unfold expectation sprob
  rw [show (∑ X ∈ slice a.n a.d, if b.offset X ∈ rankBand ⌊J⌋₊ then (0:ℝ) else 1) =
      ∑ X ∈ slice a.n a.d, if (J:ℝ) < |(prefixCount b.m X:ℝ)-b.K| then 1 else 0 by
    apply sum_congr rfl
    intro X _
    by_cases h : b.offset X ∈ rankBand ⌊J⌋₊
    · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge ((he X).mp h))]
    · rw [ite_eq_right h,ite_eq_left (lt_of_not_ge (fun hx => h ((he X).mpr hx)))]]
  simp only [smean_eq,slice,card_powersetCard,card_univ,Fintype.card_fin]

end Window.Location
