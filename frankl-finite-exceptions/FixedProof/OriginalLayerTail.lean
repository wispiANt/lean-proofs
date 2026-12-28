module

public import FixedProof.LayerDirection
public import FixedProof.LayerTail

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- The rank weights form a probability distribution on the original slice. -/
theorem rank_weights_total {n m d : ℕ} (hm : m ≤ n) (hd : d ≤ n) :
    (∑ a ∈ range (d + 1), weight n d m a) = 1 := by
  have hs : ((univ : Finset (Fin n)).powersetCard d).Nonempty := by
    apply card_pos.mp
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos hd
  have one : Locate.E (n := n) d (fun _ => 1) = 1 := by
    unfold Locate.E LastTools.smean
    exact expect_const hs _
  rw [uniform_slice_layers (m := m)] at one
  rw [← one]
  refine sum_congr rfl fun a ha => ?_
  have h : a ≤ d := by have := mem_range.mp ha; omega
  simp only [sum_const, nsmul_eq_mul, mul_one, card_slice hm h, weight, ite_eq_left h,
    Nat.cast_mul]

/-- The discarded-rank contribution to the covariance in Lemma 61,
bounded by the exact tail masses of the original family. -/
theorem outer_direction_pairing {n m d K L : ℕ} (hm : m ≤ n) (hd : d ≤ n)
    (F : Finset (Finset (Fin n))) (z : ℕ → Equiv.Perm (Fin n) → ℝ)
    {Q : ℝ} (hQ : 0 ≤ Q) (var : ∀ a, avg n m (fun σ => (z a σ) ^ 2) ≤ Q) :
    let s := (range (d + 1)).filter fun a => a + L ≤ K ∨ K + L < a
    (∑ a ∈ s, weight n d m a * |avg n m (fun σ =>
        (ind F (chain m d σ a) - if a ≤ K then 1 else 0) * z a σ)|) ≤
      √((lower m d K F L + upper m d K F L) * Q) := by
  classical
  let bottom := (range (d + 1)).filter (· + L ≤ K)
  let top := (range (d + 1)).filter (K + L < ·)
  let s := (range (d + 1)).filter fun a => a + L ≤ K ∨ K + L < a
  let p := fun a σ => ind F (chain m d σ a) - (if a ≤ K then 1 else 0)
  let W := weight n d m
  have lo (a : ℕ) (ha : a ∈ bottom) : a ≤ K := by have := (mem_filter.mp ha).2; omega
  have hi (a : ℕ) (ha : a ∈ top) : K < a := by have := (mem_filter.mp ha).2; omega
  have s_eq : s = bottom ∪ top := by
    ext a
    simp only [s, bottom, top, mem_filter, mem_union, and_or_left]
  have disj : Disjoint bottom top := disjoint_left.mpr fun a a₁ a₂ => (not_lt_of_ge (lo a a₁)) (hi a a₂)
  have mass : ∑ a ∈ s, W a * avg n m (fun σ => |p a σ|) = lower m d K F L + upper m d K F L := by
    rw [s_eq, sum_union disj]
    unfold lower upper
    congr 1
    · apply sum_congr rfl
      intro a ha
      congr 1
      rw [acc_avg, ← avg_const (n := n) (m := m) 1, ← avg_sub]
      apply avg_congr
      intro σ _
      simp only [p, ite_eq_left (lo a ha)]
      exact abs_of_nonpos (sub_nonpos.mpr (ind_le_one _ _)) |>.trans (by ring)
    · apply sum_congr rfl
      intro a ha
      congr 1
      rw [acc_avg]
      apply avg_congr
      intro σ _
      simp only [p, ite_eq_right (not_le.mpr (hi a ha)), sub_zero, abs_of_nonneg (ind_nonneg _ _)]
  have budget : ∑ a ∈ s, W a * avg n m (fun σ => (z a σ) ^ 2) ≤ Q := by
    calc
      _ ≤ ∑ a ∈ s, W a * Q := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (var a) (weight_nonneg _ _ _ _)
      _ = (∑ a ∈ s, W a) * Q := by rw [sum_mul]
      _ ≤ 1 * Q := by
        apply mul_le_mul_of_nonneg_right _ hQ
        rw [← rank_weights_total hm hd]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => weight_nonneg _ _ _ a
      _ = _ := one_mul _
  have point : ∀ a ∈ s, ∀ σ ∈ sides n m, |p a σ| ≤ 1 := by
    intro a _ σ _
    unfold p ind
    split_ifs <;> norm_num
  have mass0 : 0 ≤ lower m d K F L + upper m d K F L := by
    rw [← mass]
    exact sum_nonneg fun a _ => mul_nonneg (weight_nonneg _ _ _ a) (avg_nonneg fun _ _ => abs_nonneg _)
  have main := layer_tail_pairing s W p z (fun a _ => weight_nonneg _ _ _ a) point
  exact main.trans (Real.sqrt_le_sqrt (by rw [mass]; exact mul_le_mul_of_nonneg_left budget mass0))

end Last
