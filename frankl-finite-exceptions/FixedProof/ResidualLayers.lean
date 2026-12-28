module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Curved

set_option maxHeartbeats 800000 in
/-- The ranks between the cutoff and the central score that lie beyond the
variation margin carry their squared gap. The extra constant accounts for
integer rounding at the midpoint of the interval. -/
theorem squared_gap_of_crossed_layers (T : ℤ) (Z R : ℝ) :
    |(T : ℝ) - Z| ^ 2 ≤ 16 + 4 * R ^ 2 +
      8 * ∑ j ∈ ((Ioc (min T ⌊Z⌋) (max T ⌊Z⌋)).filter
        (fun j : ℤ => R ≤ |(j : ℝ) - Z|)), |(j : ℝ) - Z| := by
  let gap := |(T : ℝ) - Z|
  let scored := (Ioc (min T ⌊Z⌋) (max T ⌊Z⌋)).filter
    (fun j : ℤ => R ≤ |(j : ℝ) - Z|)
  change gap ^ 2 ≤ 16 + 4 * R ^ 2 + 8 * ∑ j ∈ scored, |(j : ℝ) - Z|
  have score0 : 0 ≤ ∑ j ∈ scored, |(j : ℝ) - Z| := sum_nonneg fun _ _ => abs_nonneg _
  by_cases big : 4 ≤ gap ∧ 2 * R ≤ gap
  · let M := ((T : ℝ) + Z) / 2
    let J := ⌊M⌋
    have floor_hi : (J : ℝ) ≤ M := Int.floor_le _
    have floor_lo : M < (J : ℝ) + 1 := Int.lt_floor_add_one _
    have use' {q : Finset ℤ} (sub : q ⊆ scored)
        (cards : gap / 4 ≤ (q.card : ℝ))
        (far : ∀ j ∈ q, gap / 2 ≤ |(j : ℝ) - Z|) :
        gap ^ 2 ≤ 8 * ∑ j ∈ scored, |(j : ℝ) - Z| := by
      have prod := mul_le_mul_of_nonneg_right cards (show 0 ≤ gap / 2 by linarith [big.1])
      have s : (q.card : ℝ) * (gap / 2) ≤ ∑ j ∈ q, |(j : ℝ) - Z| := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum far
      have ss := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => abs_nonneg ((j : ℝ) - Z))
      nlinarith only [prod.trans (s.trans ss)]
    have main : gap ^ 2 ≤ 8 * ∑ j ∈ scored, |(j : ℝ) - Z| := by
      rcases le_total Z (T : ℝ) with h | h
      · have gap_eq : gap = (T : ℝ) - Z := abs_of_nonneg (sub_nonneg.mpr h)
        have zT : ⌊Z⌋ ≤ T := Int.floor_le_iff.mpr (by linarith)
        have zJ : ⌊Z⌋ ≤ J := Int.floor_mono (by unfold M; linarith)
        have JT : J ≤ T := by exact_mod_cast (show (J : ℝ) ≤ (T : ℝ) by dsimp [M] at floor_hi; linarith)
        have far (j : ℤ) (hj : j ∈ Ioc J T) : gap / 2 ≤ |(j : ℝ) - Z| := by
          have jord := (mem_Ioc.mp hj).1
          have hjM : M < (j : ℝ) := Int.floor_lt.mp jord
          have hM := (le_abs_self ((j : ℝ) - Z))
          dsimp [M] at hjM
          linarith only [gap_eq, hjM, hM]
        refine use' (q := Ioc J T) ?_ ?_ far
        · intro j hj
          have hs := mem_Ioc.mp hj
          refine mem_filter.mpr ⟨?_, (by linarith only [big.2] : R ≤ gap / 2).trans (far j hj)⟩
          rw [min_eq_right zT, max_eq_left zT]
          exact mem_Ioc.mpr ⟨zJ.trans_lt hs.1, hs.2⟩
        · have eq : ((T - J).toNat : ℝ) = (T : ℝ) - (J : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr JT)
          rw [Int.card_Ioc, eq]
          dsimp [M] at floor_hi
          linarith only [gap_eq, floor_hi, big.1]
      · have gap_eq : gap = Z - (T : ℝ) := by simpa only [neg_sub] using abs_of_nonpos (sub_nonpos.mpr h)
        have Tz : T ≤ ⌊Z⌋ := Int.le_floor.mpr h
        have Jz : J ≤ ⌊Z⌋ := Int.floor_mono (by unfold M; linarith)
        have TJ : T ≤ J := Int.le_floor.mpr (by unfold M; linarith)
        have far (j : ℤ) (hj : j ∈ Ioc T J) : gap / 2 ≤ |(j : ℝ) - Z| := by
          have jle : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast (mem_Ioc.mp hj).2
          have hl := jle.trans floor_hi
          have habs := neg_le_abs ((j : ℝ) - Z)
          dsimp [M] at hl
          linarith only [gap_eq, hl, habs]
        refine use' (q := Ioc T J) ?_ ?_ far
        · intro j hj
          have hs := mem_Ioc.mp hj
          refine mem_filter.mpr ⟨?_, (by linarith only [big.2] : R ≤ gap / 2).trans (far j hj)⟩
          rw [min_eq_left Tz, max_eq_right Tz]
          exact mem_Ioc.mpr ⟨hs.1, hs.2.trans Jz⟩
        · have eq : ((J - T).toNat : ℝ) = (J : ℝ) - (T : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr TJ)
          rw [Int.card_Ioc, eq]
          dsimp [M] at floor_lo
          linarith only [gap_eq, floor_lo, big.1]
    nlinarith only [main, sq_nonneg R]
  · push Not at big
    by_cases hgap : gap < 4
    · nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hgap.le 2, sq_nonneg R, score0]
    · have leR := big (not_lt.mp hgap)
      have h := pow_le_pow_left₀ (abs_nonneg _) leR.le 2
      nlinarith only [h, score0]

/-- Pointwise summation for R62. The layer charge already includes the
Gaussian atom comparison and the clipped absolute score. -/
theorem weighted_residual_of_layer_charge (T : ℤ) (Z R P γ w : ℝ)
    (γ0 : 0 < γ) (w0 : 0 ≤ w) (charge : ℤ → ℝ)
    (compare : ∀ j ∈ (Ioc (min T ⌊Z⌋) (max T ⌊Z⌋)).filter
      (fun j : ℤ => R ≤ |(j : ℝ) - Z|), γ * w * |(j : ℝ) - Z| ≤ P * charge j) :
    w * |(T : ℝ) - Z| ^ 2 ≤ w * (16 + 4 * R ^ 2) +
      8 * (P / γ) * ∑ j ∈ (Ioc (min T ⌊Z⌋) (max T ⌊Z⌋)).filter
        (fun j : ℤ => R ≤ |(j : ℝ) - Z|), charge j := by
  let s := (Ioc (min T ⌊Z⌋) (max T ⌊Z⌋)).filter
    (fun j : ℤ => R ≤ |(j : ℝ) - Z|)
  change _ ≤ _ + 8 * (P / γ) * ∑ j ∈ s, charge j
  have sumCharge : γ * w * (∑ j ∈ s, |(j : ℝ) - Z|) ≤ P * ∑ j ∈ s, charge j := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum compare
  have paid : w * (∑ j ∈ s, |(j : ℝ) - Z|) ≤ (P / γ) * ∑ j ∈ s, charge j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ γ0]
    linarith only [sumCharge]
  have res := mul_le_mul_of_nonneg_left (squared_gap_of_crossed_layers T Z R) w0
  have h := mul_le_mul_of_nonneg_left paid (show 0 ≤ (8 : ℝ) by norm_num)
  linarith only [res, h]

end Curved
