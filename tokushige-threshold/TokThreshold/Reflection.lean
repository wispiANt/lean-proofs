module

public import TokThreshold.Shadow
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Pairing levels in a restriction gives both comparison at complementary
biases and a first-moment estimate at uniform bias. -/
open Finset EF
namespace TokThreshold
variable {m s : ℕ} {H : Family m}

theorem pairedSum (inc : Increasing H) (pair : Pair s H)
    (U : PointSet m) (f : ℕ → ℝ)
    (test : ∀ k, s ≤ k → 2*k ≤ U.card+s →
      f k ≤ 0 ∧ f (U.card+s-k) = -f k) :
    0 ≤ ∑ X ∈ H with X ⊆ U, f X.card := by
  let a := fun k => (layer H U k).card
  let g := fun k => (a k : ℝ) * f k
  have low (k : ℕ) (hk : 2*k ≤ U.card+s) : 0 ≤ g k + g (U.card+s-k) := by
    by_cases h : s ≤ k
    · obtain ⟨hf,he⟩ := test k h hk
      have hc : (a k : ℝ) ≤ a (U.card+s-k) := by
        exact_mod_cast reflectedCount inc pair U hk
      unfold g
      rw [he, mul_neg, ← sub_eq_add_neg, ← sub_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc) hf
    have empty (j : ℕ) (hj : j < s ∨ U.card < j) : layer H U j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨hX,hu,hc⟩ := mem_filter.mp hx
      have hs := pair X hX X hX
      rw [inter_self] at hs
      have := card_le_card hu
      omega
    simp [g,a,empty k (by omega),empty (U.card+s-k) (by omega)]
  have both : 0 ≤ ∑ k ∈ range (U.card+s+1), (g k + g (U.card+s+1-1-k)) := by
    apply sum_nonneg
    intro k hk
    rw [mem_range] at hk
    rw [Nat.add_sub_cancel]
    by_cases h : 2*k ≤ U.card+s
    · exact low k h
    rw [add_comm]
    simpa only [Nat.sub_sub_self (show k ≤ U.card+s by omega)] using
      low (U.card+s-k) (by omega)
  rw [sum_add_distrib, sum_range_reflect] at both
  have map : ∀ X ∈ H.filter (fun X => X ⊆ U), X.card ∈ range (U.card+s+1) := by
    intro X hX
    have := card_le_card (mem_filter.mp hX).2
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to' map f]
  simp only [sum_const, nsmul_eq_mul, filter_filter]
  change 0 ≤ ∑ k ∈ range (U.card+s+1), g k
  linarith

theorem halfMoment (inc : Increasing H) (pair : Pair s H) (U : PointSet m) :
    0 ≤ ∑ X ∈ H with X ⊆ U, (2*(X.card : ℝ) - U.card - s) := by
  apply pairedSum inc pair U (fun k => 2*(k : ℝ) - U.card - s)
  intro k _ hk
  have h : (2:ℝ)*k ≤ (U.card : ℝ)+s := by exact_mod_cast hk
  rw [Nat.cast_sub (by omega : k ≤ U.card+s), Nat.cast_add]
  constructor <;> linarith

theorem reflection : Reflection := by
  intro m s H inc pair u hu hh
  let v := 1-u
  have uv : u ≤ v := by unfold v; linarith
  let f := fun k : ℕ => v^(k-s)*u^(m-k) - u^(k-s)*v^(m-k)
  have hp : 0 ≤ ∑ X ∈ H, f X.card := by
    have ht : ∀ k, s ≤ k → 2*k ≤ (univ : PointSet m).card+s →
        f k ≤ 0 ∧ f ((univ : PointSet m).card+s-k) = -f k := by
      simp only [card_univ, Fintype.card_fin]
      intro k hsk hk
      unfold f
      constructor
      · apply sub_nonpos.mpr
        have e : m-k = (k-s)+(m+s-2*k) := by omega
        rw [e, pow_add, pow_add v (k-s)]
        calc
          _ = u^(k-s)*(v^(k-s)*u^(m+s-2*k)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hu.le uv _) (pow_nonneg (hu.le.trans uv) _)) (pow_nonneg hu.le _)
      · rw [show m+s-k-s = m-k by omega, show m-(m+s-k) = k-s by omega]
        ring
    simpa using pairedSum inc pair univ f ht
  change (v/u)^s * μ u H ≤ μ v H
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hu s)]
  apply sub_nonneg.mp
  have h := mul_nonneg (mul_nonneg (pow_nonneg hu.le s)
    (pow_nonneg (hu.le.trans uv) s)) hp
  convert h using 1
  unfold μ
  rw [sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun X hx => ?_
  have hs := pair X hx X hx
  rw [inter_self] at hs
  have ve : 1-v = u := by unfold v; ring
  change v^X.card * (1-v)^(m-X.card)*u^s - v^s*(u^X.card*v^(m-X.card)) = _
  rw [ve]
  unfold f
  conv_lhs =>
    rw [← Nat.add_sub_of_le hs, pow_add, pow_add u s, Nat.add_sub_of_le hs]
  ring
end TokThreshold
