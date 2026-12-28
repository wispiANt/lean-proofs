module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The pointwise rounding argument near the block in §6. -/

open Finset
open scoped BigOperators

namespace Bounded45

noncomputable def roundedWeight (w : ℝ) : ℝ := if 1 / 2 ≤ w then 1 else 0

noncomputable def roundingError {A : Type*} (w : A → ℝ) (X : Finset A) : ℝ :=
  ∑ x ∈ X, |w x - roundedWeight (w x)|

private theorem sum_roundedWeight {A : Type*} (X : Finset A) (w : A → ℝ) :
    (∑ x ∈ X, roundedWeight (w x)) = ((X.filter fun x => 1 / 2 ≤ w x).card : ℝ) := by
  simp [roundedWeight]

/-- In the unit interval, the rounding loss is the continuous distance to
the nearest endpoint. -/
theorem weight_rounding_loss {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    |w - roundedWeight w| = min w (1 - w) := by
  unfold roundedWeight
  split_ifs with h
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    linarith
  · rw [sub_zero, abs_of_nonneg h₀, min_eq_left (by linarith)]

/-- The total rounding loss controls the size of the rounded block directly.
Convergence of the threshold counts follows from convergence of the first
moment and vanishing rounding loss. -/
theorem roundedSize_error_le {A : Type*} (U : Finset A) (w : A → ℝ) :
    |(∑ x ∈ U, w x) - ((U.filter fun x => 1 / 2 ≤ w x).card : ℝ)| ≤ roundingError w U := by
  rw [← sum_roundedWeight, ← sum_sub_distrib, roundingError]
  exact abs_sum_le_sum_abs _ _

/-- The mass bound on a member gives an integer upper bound on its rounded
rank as soon as the total and member rounding losses fit below the next integer. -/
theorem roundedRank_le {A : Type*} (U X : Finset A) (w : A → ℝ)
    {r t e : ℝ} (hr : 0 < r) (K : ℕ)
    (hX : (∑ x ∈ X, w x) ≤ ((∑ x ∈ U, w x) - t) / r + e)
    (hgap : (((U.filter fun x => 1 / 2 ≤ w x).card : ℝ) - t) / r +
        roundingError w U / r + e + roundingError w X < K + 1) :
    (X.filter fun x => 1 / 2 ≤ w x).card ≤ K := by
  have hU : (∑ x ∈ U, w x) ≤ ((U.filter fun x => 1 / 2 ≤ w x).card : ℝ) + roundingError w U := by
    rw [← sum_roundedWeight U w, roundingError, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := le_abs_self (w x - roundedWeight (w x)); linarith
  have hXE : ((X.filter fun x => 1 / 2 ≤ w x).card : ℝ) ≤ (∑ x ∈ X, w x) + roundingError w X := by
    rw [← sum_roundedWeight X w, roundingError, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := neg_abs_le (w x - roundedWeight (w x)); linarith
  have hDiv := div_le_div_of_nonneg_right (sub_le_sub_right hU t) hr.le
  rw [add_sub_right_comm, add_div] at hDiv
  have hstrict : ((X.filter fun x => 1 / 2 ≤ w x).card : ℝ) < (K : ℝ) + 1 := by
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hstrict)

/-- A one-sided error bound against a smaller comparison family controls the
missing proportion of any rank inside the comparison family. -/
theorem rankDensity_of_oneSided {A : Type*} [DecidableEq A]
    {D B R : Finset A} {δ : ℝ} (hB : B.card ≤ D.card) (hR : R ⊆ B)
    (hmiss : ((D \ B).card : ℝ) ≤ δ * R.card) :
    (1 - δ) * R.card ≤ ((D ∩ R).card : ℝ) := by
  have hDB := card_sdiff_add_card_inter D B
  have hBD := card_sdiff_add_card_inter B D
  rw [inter_comm B D] at hBD
  have hBD' : (B \ D).card ≤ (D \ B).card := by omega
  have hRD : (R \ D).card ≤ (D \ B).card :=
    (card_le_card (sdiff_subset_sdiff hR subset_rfl)).trans hBD'
  have hci : ((R \ D).card : ℝ) + (D ∩ R).card = R.card := by
    exact_mod_cast (show (R \ D).card + (D ∩ R).card = R.card by
      rw [inter_comm D R, card_sdiff_add_card_inter])
  have hRD' : ((R \ D).card : ℝ) ≤ (D \ B).card := by exact_mod_cast hRD
  nlinarith

/-- The fixed-deficit recovery gap in §6, with the available capacity positive. -/
theorem fixedDeficit_gap {c d K L : ℝ} (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hL : 0 < L) (hcap : 0 < d - c * (K + L)) :
    1 < c * (d - K) / (d - c * (K + L)) := by
  have hcd : d ≤ c * d := by
    calc
      d = 1 * d := by simp
      _ ≤ c * d := mul_le_mul_of_nonneg_right hc hd
  have hcL : 0 < c * L := mul_pos (by linarith) hL
  rw [lt_div_iff₀ hcap, one_mul]
  nlinarith

end Bounded45
