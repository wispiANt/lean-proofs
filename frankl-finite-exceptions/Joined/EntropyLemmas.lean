module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- The unnormalized finite relative entropy used for §2.14. The support
condition is stated in the lemmas that require it. -/
noncomputable def relativeEntropy {α : Type*} (s : Finset α) (p q : α → ℝ) : ℝ :=
  ∑ i ∈ s, p i * Real.log (p i / q i)

private theorem relativeEntropy_ge_difference {α : Type*} (s : Finset α)
    {p q : α → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsupp : ∀ i ∈ s, 0 < p i → 0 < q i) :
    (∑ i ∈ s, p i) - (∑ i ∈ s, q i) ≤ relativeEntropy s p q := by
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  rcases eq_or_lt_of_le (hp i hi) with h | h
  · rw [← h, zero_mul, zero_sub]
    exact neg_nonpos.mpr (hq i hi)
  · have hqi := hsupp i hi h
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqi h)
    have hmul := mul_le_mul_of_nonneg_left hlog h.le
    rw [Real.log_div hqi.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne',
      mul_one] at hmul
    rw [Real.log_div h.ne' hqi.ne']
    linarith

/-- The finite log-sum inequality, allowing zero weights on either side when
the first support is contained in the second. -/
theorem entropy_log_sum {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsupp : ∀ i ∈ s, 0 < p i → 0 < q i) :
    let P := ∑ i ∈ s, p i
    let Q := ∑ i ∈ s, q i
    P * Real.log (P / Q) ≤ relativeEntropy s p q := by
  classical
  let P := ∑ i ∈ s, p i
  let Q := ∑ i ∈ s, q i
  change P * Real.log (P / Q) ≤ _
  have hP : 0 ≤ P := sum_nonneg hp
  have hQ : 0 ≤ Q := sum_nonneg hq
  rcases eq_or_lt_of_le hP with hP₀ | hP₀
  · have hzero (i : α) (hi : i ∈ s) : p i = 0 :=
      le_antisymm ((single_le_sum (fun j hj => hp j hj) hi).trans_eq hP₀.symm) (hp i hi)
    rw [← hP₀, zero_mul, relativeEntropy, sum_eq_zero fun i hi => by simp [hzero i hi]]
  · have hQ₀ : 0 < Q := by
      by_contra! h
      have hzero (i : α) (hi : i ∈ s) : q i = 0 :=
        le_antisymm (le_trans (single_le_sum (fun j hj => hq j hj) hi) h) (hq i hi)
      have hpzero (i : α) (hi : i ∈ s) : p i = 0 := by
        apply le_antisymm _ (hp i hi)
        by_contra! hpi
        exact (hsupp i hi hpi).ne' (hzero i hi)
      exact hP₀.ne' (sum_eq_zero hpzero)
    let r i := P / Q * q i
    have hr (i : α) (hi : i ∈ s) : 0 ≤ r i :=
      mul_nonneg (div_nonneg hP hQ) (hq i hi)
    have hrpos (i : α) (hi : i ∈ s) (hpi : 0 < p i) : 0 < r i :=
      mul_pos (div_pos hP₀ hQ₀) (hsupp i hi hpi)
    have hsum : ∑ i ∈ s, r i = P := by
      simp only [r, ← mul_sum]
      exact div_mul_cancel₀ _ hQ₀.ne'
    have h := relativeEntropy_ge_difference s hp hr hrpos
    rw [hsum, sub_self] at h
    have heq : relativeEntropy s p r =
        relativeEntropy s p q - P * Real.log (P / Q) := by
      unfold relativeEntropy
      rw [show P * Real.log (P / Q) = ∑ i ∈ s, p i * Real.log (P / Q) from sum_mul ..,
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      rcases eq_or_lt_of_le (hp i hi) with hpi | hpi
      · simp [← hpi]
      · have hqi := hsupp i hi hpi
        have hPQ := div_pos hP₀ hQ₀
        rw [show p i / r i = (p i / q i) / (P / Q) by dsimp [r]; field_simp,
          Real.log_div (div_pos hpi hqi).ne' hPQ.ne', mul_sub]
    linarith [heq]

/-- Finite data processing under a deterministic map. -/
theorem entropy_data_processing {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (p q : α → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hsupp : ∀ i ∈ s, 0 < p i → 0 < q i) :
    relativeEntropy (s.image f) (fun y => ∑ i ∈ s.filter (fun i => f i = y), p i)
      (fun y => ∑ i ∈ s.filter (fun i => f i = y), q i) ≤ relativeEntropy s p q := by
  unfold relativeEntropy
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi)]
  apply sum_le_sum
  intro y _
  exact entropy_log_sum _ _ _
    (fun i hi => hp i (mem_filter.mp hi).1)
    (fun i hi => hq i (mem_filter.mp hi).1)
    (fun i hi => hsupp i (mem_filter.mp hi).1)


/-- Relative entropy splits into marginal entropy and conditional entropy
for two coordinates of a finite law, including rows of zero mass. -/
theorem entropy_chain_rule {α β : Type*} (s : Finset α) (t : Finset β)
    (p q : α → β → ℝ) (hp : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ p i j)
    (hq : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ q i j)
    (hsupp : ∀ i ∈ s, ∀ j ∈ t, 0 < p i j → 0 < q i j) :
    let P i := ∑ j ∈ t, p i j
    let Q i := ∑ j ∈ t, q i j
    relativeEntropy (s ×ˢ t) (fun ij => p ij.1 ij.2) (fun ij => q ij.1 ij.2) =
      relativeEntropy s P Q +
        ∑ i ∈ s, P i *
          relativeEntropy t (fun j => p i j / P i) (fun j => q i j / Q i) := by
  classical
  let P i := ∑ j ∈ t, p i j
  let Q i := ∑ j ∈ t, q i j
  change _ = relativeEntropy s P Q + _
  unfold relativeEntropy
  rw [sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hP : ∀ j ∈ t, p i j ≤ P i := fun j hj => single_le_sum (hp i hi) hj
  have hQ : ∀ j ∈ t, q i j ≤ Q i := fun j hj => single_le_sum (hq i hi) hj
  rw [show P i * Real.log (P i / Q i) = ∑ j ∈ t, p i j * Real.log (P i / Q i)
      from sum_mul .., mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rcases eq_or_lt_of_le (hp i hi j hj) with hj₀ | hj₀
  · simp [← hj₀]
  · have hj₁ := hsupp i hi j hj hj₀
    have hPi := hj₀.trans_le (hP j hj)
    have hQi := hj₁.trans_le (hQ j hj)
    rw [show p i j / q i j =
        P i / Q i * ((p i j / P i) / (q i j / Q i)) by
          field_simp [hPi.ne', hQi.ne', hj₁.ne']]
    rw [Real.log_mul (div_pos hPi hQi).ne' (div_pos (div_pos hj₀ hPi) (div_pos hj₁ hQi)).ne']
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hPi.ne']


/-- The summation step of §2.14(a): a prefix of a nondecreasing
sequence of conditional entropy increments has smaller average. -/
theorem entropy_prefix_le {k b : ℕ} (hb : b ≤ k) (e : ℕ → ℝ)
    (he : ∀ i j : ℕ, i ≤ j → j < k → e i ≤ e j) :
    (∑ i ∈ range b, e i) ≤ (b : ℝ) / k * (∑ i ∈ range k, e i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : b = 0 := Nat.eq_zero_of_le_zero hb
    simp [this]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let S := ∑ i ∈ range b, e i
  let T := ∑ j ∈ range (k-b), e (b+j)
  have hST : S + T = ∑ i ∈ range k, e i := by
    dsimp [S, T]
    rw [← sum_range_add, Nat.add_sub_of_le hb]
  have hsum : ((k-b : ℕ) : ℝ) * S ≤ b * T := calc
    _ = ∑ _j ∈ range (k-b), S := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ range (k-b), (b : ℝ) * e (b+j) := by
      apply sum_le_sum
      intro j hj
      have hjk : b + j < k := by have := mem_range.mp hj; omega
      calc
        S ≤ ∑ _i ∈ range b, e (b+j) :=
          sum_le_sum fun i hi => he i (b + j) (by have := mem_range.mp hi; omega) hjk
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by rw [mul_sum]
  rw [← hST, div_mul_eq_mul_div]
  apply (le_div_iff₀ hkR).2
  rw [Nat.cast_sub hb] at hsum
  change S * k ≤ _
  linarith

end WindowCompare
