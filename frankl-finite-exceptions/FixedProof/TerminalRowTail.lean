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
public import FixedProof.Scores.L39D
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

private theorem ordered_side_tail {α : Type*} [DecidableEq α] {U : Finset α} {c : α → ℝ}
    (hc : ∑ x ∈ U, c x = 0) (P : Finset (Fin U.card)) (q : ℕ) (hq : 2 ≤ q)
    {A : ℝ} (hA : 0 < A) :
    (𝔼 w : Od U, ii (A < |∑ x ∈ w.im P, c x|)) ≤
      2 * momC q * (√(∑ x ∈ U, c x ^ 2) / A) ^ q := by
  have cond (w : Od U) : ii (A < |∑ x ∈ w.im P, c x|) ≤ |∑ x ∈ w.im P, c x| ^ q / A ^ q := by
    unfold ii
    split_ifs with w'
    · rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hA.le w'.le q
    · positivity
  refine (expect_le_expect fun w _ => cond w).trans ?_
  rw [← expect_div, div_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [expect_im P (fun X => |∑ x ∈ X, c x| ^ q)]
  exact (by
    have b := smean_abs_rpow_le_norm (card_le_card (subset_univ P) |>.trans_eq (by simp))
      hc (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    simpa only [smean, Real.rpow_natCast] using b :
    (𝔼 X ∈ powersetCard P.card U, |∑ x ∈ X, c x| ^ q) ≤
      2 * momC q * √(∑ x ∈ U, c x ^ 2) ^ q)

set_option maxHeartbeats 1200000 in
/-- The exceptional terminal row for Proposition 60 has small
probability. The side score at the random cutoff is paid for by
fixed-rank moments summed over the clip. -/
theorem terminal_side_score_tail {α : Type*} [DecidableEq α]
    {U V : Finset α} {c : α → ℝ} {f : ℤ → Finset α → Finset α → Prop} {κ e B L : ℤ}
    (hcU : ∑ x ∈ U, c x = 0) (hcV : ∑ x ∈ V, c x = 0)
    (q : ℕ) (hq : 2 ≤ q) {A R : ℝ} (hA : 0 < A) (hR : 0 ≤ R)
    (normU : √(∑ x ∈ U, c x ^ 2) ≤ R) (normV : √(∑ x ∈ V, c x ^ 2) ≤ R)
    (cutfit : ∀ w : Od U, ∀ w' : Od V, co f κ e B L w w' ∈ Icc (-B) L) :
    let X := XT (U := U) (V := V) f κ e B L
    let Y := YT (U := U) (V := V) f κ e B L
    E2 U V (fun w w' => ii (¬ (|∑ x ∈ X w w', c x| ≤ A ∧ |∑ x ∈ Y w w', c x| ≤ A))) ≤
      ((Icc (-B) L).card : ℝ) * (4 * momC q * (R / A) ^ q) := by
  intro X Y
  let J := Icc (-B) L
  let p (j : ℤ) (w : Od U) := ii (A < |∑ x ∈ w.im (pI U κ j), c x|)
  let p' (j : ℤ) (w : Od V) := ii (A < |∑ x ∈ w.im (pO V e j), c x|)
  have oneSide {I : Finset α} (hcent : ∑ x ∈ I, c x = 0)
      (hnorm : √(∑ x ∈ I, c x ^ 2) ≤ R) (P : Finset (Fin I.card)) :
      (𝔼 w : Od I, ii (A < |∑ x ∈ w.im P, c x|)) ≤ 2 * momC q * (R / A) ^ q :=
    (ordered_side_tail hcent P q hq hA).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hnorm hA.le) q) (by have := momC_pos (q : ℝ); positivity))
  have point (w : Od U) (w' : Od V) :
      ii (¬ (|∑ x ∈ X w w', c x| ≤ A ∧ |∑ x ∈ Y w w', c x| ≤ A)) ≤
      ∑ j ∈ J, (p j w + p' j w') := by
    refine le_trans ?_ (single_le_sum (fun j _ => add_nonneg (ii_nonneg _) (ii_nonneg _)) (cutfit w w'))
    change ii (¬ (|∑ x ∈ X w w', c x| ≤ A ∧ |∑ x ∈ Y w w', c x| ≤ A)) ≤
      ii (A < |∑ x ∈ X w w', c x|) + ii (A < |∑ x ∈ Y w w', c x|)
    by_cases hx : |∑ x ∈ X w w', c x| ≤ A
    · by_cases hy : |∑ x ∈ Y w w', c x| ≤ A
      · rw [ii_false (not_not.mpr ⟨hx, hy⟩), ii_false (not_lt_of_ge hx), ii_false (not_lt_of_ge hy)]
        norm_num
      · rw [ii_true (lt_of_not_ge hy)]
        exact (ii_le _).trans (le_add_of_nonneg_left (ii_nonneg _))
    · rw [ii_true (lt_of_not_ge hx)]
      exact (ii_le _).trans (le_add_of_nonneg_right (ii_nonneg _))
  refine (E2_mono point).trans ?_
  rw [E2_sum]
  calc
    _ ≤ ∑ _j ∈ J, 4 * momC q * (R / A) ^ q := by
      refine sum_le_sum fun j _ => ?_
      rw [E2_add]
      have h₁ : E2 U V (fun w _ => p j w) = 𝔼 w : Od U, p j w := by simp [E2]
      have h₂ : E2 U V (fun _ w' => p' j w') = 𝔼 w' : Od V, p' j w' := by simp [E2]
      rw [h₁, h₂]
      linarith only [oneSide hcU normU (pI U κ j), oneSide hcV normV (pO V e j)]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Last
