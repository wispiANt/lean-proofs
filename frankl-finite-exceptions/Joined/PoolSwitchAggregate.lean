module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Joined.PoolTrace

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- If the selected row has not yet fallen behind by a full remaining
original row, either switch test forces a small remaining pool. -/
theorem pool_first_switch_pool_small {s : PoolCounts} {R : ℝ}
    (hR : 16 ≤ R) (hbefore : s.switched = false) (hswitch : s.switch R = true)
    (hsmall : s.selected < 2*s.original) :
    (s.pool : ℝ) < Real.sqrt R * s.original := by
  have hs : (4 : ℝ) ≤ Real.sqrt R := by
    have hs := Real.sqrt_le_sqrt hR
    norm_num at hs
    exact hs
  have hsmall' : (s.selected : ℝ) < 2*s.original := by exact_mod_cast hsmall
  simp only [PoolCounts.switch, hbefore, Bool.false_or, decide_eq_true_eq] at hswitch
  rcases hswitch with h | h
  · exact h
  · have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ (s.original : ℝ) by positivity)
    linarith

/-- At a first switch with `j` original members left, a fixed cut contains
too many original members or too few pool members. This uses only the
nesting of cuts in the exposure order. -/
theorem pool_switch_cut_dichotomy {α : Type*} [DecidableEq α] (X Q S T : Finset α)
    (hnest : S ⊆ T ∨ T ⊆ S) {j : ℕ} {t : ℝ}
    (hx : (X ∩ T).card = j) (hq : ((Q ∩ T).card : ℝ) < t^2*j) :
    j ≤ (X ∩ S).card ∨ ((Q ∩ S).card : ℝ) ≤ t^2*j := by
  rcases hnest with h | h
  · right
    have hle : ((Q ∩ S).card : ℝ) ≤ (Q ∩ T).card := by
      exact_mod_cast (card_le_card (inter_subset_inter (subset_refl Q) h))
    exact hle.trans hq.le
  · left
    rw [← hx]
    exact card_le_card (inter_subset_inter (subset_refl X) h)

/-- Sum the tail charge over the possible remaining counts. -/
theorem pool_switch_charge_sum {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ)
    (x : Ω → ℕ) (k : ℕ) (A : Ω → Prop) [DecidablePred A]
    (hx : ∀ i ∈ S, x i ≤ k)
    (hp : ∀ j ≤ k, 0 < j → (∑ i ∈ S.filter (fun i => x i = j ∧ A i), p i) ≤
      2 * Real.exp (-(j : ℝ)/8)) :
    (∑ i ∈ S.filter A, p i * (x i : ℝ)) ≤ ∑' j : ℕ, 2 * j * Real.exp (-(j : ℝ)/8) := by
  classical
  let f (j : ℕ) := 2 * (j : ℝ) * Real.exp (-(j : ℝ)/8)
  have hf : Summable f := by
    have hbase : ‖Real.exp (-(1 : ℝ)/8)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      norm_num
    have hh := (summable_pow_mul_geometric_of_norm_lt_one 1 hbase).mul_left (2 : ℝ)
    convert hh using 1
    funext j
    simp only [f, pow_one, ← Real.exp_nat_mul]
    rw [show (j : ℝ) * (-1/8) = -(j : ℝ)/8 by ring]
    ring
  have hf₀ (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  calc
    _ = ∑ j ∈ range (k+1), ∑ i ∈ (S.filter A).filter (fun i => x i = j), p i * (x i : ℝ) :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hx i (mem_filter.mp hi).1))) _).symm
    _ ≤ ∑ j ∈ range (k+1), f j := by
      apply sum_le_sum
      intro j hj
      have he : (∑ i ∈ (S.filter A).filter (fun i => x i = j), p i * (x i : ℝ)) =
          (∑ i ∈ S.filter (fun i => x i = j ∧ A i), p i) * j := by
        rw [sum_mul, filter_filter]
        simp only [and_comm (a := A _)]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2.1]
      rw [he]
      rcases Nat.eq_zero_or_pos j with rfl | hj₀
      · simp [f]
      · have hh := hp j (Nat.le_of_lt_succ (mem_range.mp hj)) hj₀
        exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg j)).trans_eq (by dsimp [f]; ring)
    _ ≤ _ := hf.sum_le_tsum _ (fun j _ => hf₀ j)

end WindowCompare
