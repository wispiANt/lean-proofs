module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.ResidualDefectAverage
public import Joined.LastTools.Moments
public import FixedProof.CutLongWindow

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical Pointwise

namespace Last

set_option maxHeartbeats 1000000 in
/-- A fixed high moment of the inside count bounds the original mass
above the long clip. The coefficient norm for that count is at most
the square-root width, independently of the total population. -/
theorem upper_tail_of_count_moment {r n m t u d K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (hL : 0 < L) (center : (d : ℝ) * (m / n : ℝ) - K ≤ (L : ℝ) / 2)
    (q : ℕ) (hq : 2 ≤ q) :
    upper m d K F L ≤ 2 * momC q * (2 * √(m : ℝ) / L) ^ q := by
  let I := inside n m
  let p := (m : ℝ) / n
  let c := fun i : Fin n => (if i ∈ I then (1 : ℝ) else 0) - p
  let g := fun X : Finset (Fin n) => if K + L < (X ∩ I).card then (1 : ℝ) else 0
  have n0 : (0 : ℝ) < n := by
    have := cut.N0
    exact_mod_cast (by omega : 0 < n)
  have cardI : I.card = m := card_inside cut.mn
  have p0 : 0 ≤ p := by dsimp [p]; positivity
  have ps : p * n = m := div_mul_cancel₀ _ n0.ne'
  have p1 : p ≤ 1 := (div_le_one n0).mpr (by exact_mod_cast cut.mn)
  have cap : (0 : ℝ) < L := by exact_mod_cast hL
  have char (X : Finset (Fin n)) : (∑ x ∈ X, if x ∈ I then (1 : ℝ) else 0) = (X ∩ I).card := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
  have c0 : ∑ x ∈ (univ : Finset (Fin n)), c x = 0 := by
    simp only [c, sum_sub_distrib, char, univ_inter, sum_const, cardI,
      nsmul_eq_mul, card_univ, Fintype.card_fin]
    change (m : ℝ) - n * p = _
    linarith only [mul_comm p (n : ℝ), ps]
  have c2 : (∑ x : Fin n, c x ^ 2) ≤ (m : ℝ) := by
    have step (x : Fin n) :
        c x ^ 2 = (if x ∈ I then (1 : ℝ) else 0) * (1 - 2 * p) + p ^ 2 := by
      dsimp [c]
      split_ifs <;> ring
    simp_rw [step]
    rw [sum_add_distrib, ← sum_mul, char, univ_inter, cardI, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    change (m : ℝ) * (1 - 2 * p) + n * p ^ 2 ≤ m
    nlinarith only [congrArg (· * p) ps, mul_nonneg cut.m0'.le p0]
  have mean (X : Finset (Fin n)) (hX : X.card = d) :
      (∑ x ∈ X, c x) = (X ∩ I).card - (d : ℝ) * p := by
    simp only [c, sum_sub_distrib, char, sum_const, nsmul_eq_mul, hX]
  have top : upper m d K F L ≤ Locate.E d g := by
    rw [← weight_sum_slice cut.hdm g]
    unfold upper
    refine (sum_le_sum fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun a _ _ => mul_nonneg (weight_nonneg _ _ _ _) (avg_nonneg fun σ _ => by
        dsimp [g]; split_ifs <;> norm_num)))
    have ⟨aD, aTop⟩ := mem_filter.mp ha
    by_cases am : a ≤ m
    · have aD' : a ≤ d := by have := mem_range.mp aD; omega
      have sl := start_mem_slice (d := d) cut.mn am aD' (by have := cut.hdm; omega)
      have aOne : avg n m (fun σ => g (chain m d σ a)) = 1 := by
        rw [← avg_const (n := n) (m := m) 1]
        apply avg_congr
        intro σ hσ
        have e := (mem_slice.mp (smul_slice hσ sl)).2
        change (σ • start n m d a ∩ I).card = a at e
        simp only [g, chain_eq, e, ite_eq_left aTop]
      rw [aOne]
      exact mul_le_mul_of_nonneg_left (acc_le_one F a) (weight_nonneg _ _ _ _)
    · rw [weight_zero (Or.inl (lt_of_not_ge am)), zero_mul, zero_mul]
  refine top.trans ?_
  have hg : Locate.E d g ≤ Locate.E d (fun X => |∑ x ∈ X, c x| ^ q / ((L : ℝ) / 2) ^ q) := by
    apply Locate.E_mono
    intro X hx
    by_cases h : K + L < (X ∩ I).card
    · rw [show g X = 1 from ite_eq_left h, le_div_iff₀ (by positivity), one_mul]
      have shifted := mean X hx
      have hh : (K : ℝ) + L ≤ (X ∩ I).card := by exact_mod_cast h.le
      exact pow_le_pow_left₀ (by positivity) ((show (L : ℝ) / 2 ≤ ∑ x ∈ X, c x by
        dsimp only [p] at shifted
        linarith only [shifted, hh, center]).trans (le_abs_self _)) q
    · rw [show g X = 0 from ite_eq_right h]
      positivity
  refine hg.trans ?_
  unfold Locate.E LastTools.smean
  rw [← expect_div]
  have mom := smean_abs_rpow_le_norm (M := (univ : Finset (Fin n)))
    (k := d) (by rw [card_univ, Fintype.card_fin]; have := cut.hdm; omega) c0
    (by exact_mod_cast hq : (2 : ℝ) ≤ q)
  simp only [smean, Real.rpow_natCast] at mom
  have inc := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt c2) q
  have coeff : 0 ≤ 2 * momC q := by have := momC_pos (q : ℝ); positivity
  refine (div_le_div_of_nonneg_right (mom.trans (mul_le_mul_of_nonneg_left inc coeff))
    (by positivity : 0 ≤ ((L : ℝ) / 2) ^ q)).trans_eq ?_
  rw [mul_div_assoc, ← div_pow]
  ring

end Last
