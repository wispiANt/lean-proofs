module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

private theorem slice_mark_expansion {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (g : Finset α → ℝ) (b : α → ℝ) :
    smean M k (fun X => g X * ∑ x ∈ X, b x) =
      ∑ x ∈ M, b x * smean M k (fun X => if x ∈ X then g X else 0) := by
  calc
    _ = smean M k (fun X => ∑ x ∈ M, b x * (if x ∈ X then g X else 0)) := by
      apply smean_congr
      intro X hX _
      simp only [mul_ite, mul_zero, ← sum_filter]
      have he : M.filter (fun x => x ∈ X) = X := by
        ext x
        exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨hX hx, hx⟩⟩
      rw [he, mul_sum]
      exact sum_congr rfl fun x _ => mul_comm _ _
    _ = _ := by rw [smean_sum]; simp only [smean_mul_left]

/-- For a uniform k-subset and a uniform label in its population, compare
the conditional means of a test given inclusion or exclusion of that label.
This is the shared-label L² estimate for the first-order correction
in §32.6. The population may be a fixed complement of other labels. -/
theorem trial_mark_link_L2 {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (hk : 0 < k) (hhalf : 2 * k ≤ M.card)
    (g : Finset α → ℝ) :
    let p : ℝ := k / M.card
    let hit (x : α) := smean M k (fun X => if x ∈ X then g X else 0)
    let mean := smean M k g
    (𝔼 x ∈ M, (hit x / p - (mean - hit x) / (1 - p)) ^ 2) ≤
      (4 / (k : ℝ)) * smean M k (fun X => g X ^ 2) := by
  intro p hit mean
  have hkM : k ≤ M.card := by omega
  have hn2 : 2 ≤ M.card := by omega
  have hn : 0 < (M.card : ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < p := div_pos hk' hn
  have hp2 : p ≤ 1 / 2 := by
    apply (div_le_iff₀ hn).2
    have hh : (2 : ℝ) * k ≤ M.card := by exact_mod_cast hhalf
    linarith
  have hp1 : 0 < 1 - p := by linarith
  have hpM : p * (M.card : ℝ) = k := div_mul_cancel₀ _ hn.ne'
  let b (x : α) := hit x - p * mean
  let Q : ℝ := ∑ x ∈ M, b x ^ 2
  let V := (k : ℝ) * (M.card - k) / (M.card * (M.card - 1))
  let U := smean M k (fun X => g X ^ 2)
  have hU : 0 ≤ U := smean_nonneg fun _ _ _ => sq_nonneg _
  have hsum : (∑ x ∈ M, hit x) = (k : ℝ) * mean := by
    have he := slice_mark_expansion M k g (fun _ => 1)
    simp only [one_mul, sum_const, nsmul_eq_mul] at he
    rw [← he, ← smean_mul_left]
    apply smean_congr
    intro X _ hX
    simp [hX, mul_comm]
  have hb : ∑ x ∈ M, b x = 0 := by
    simp only [b, sum_sub_distrib, hsum, sum_const, nsmul_eq_mul]
    rw [show (M.card : ℝ) * (p * mean) = (p * M.card) * mean by ring, hpM, sub_self]
  have hcov : smean M k (fun X => g X * ∑ x ∈ X, b x) = Q := by
    rw [slice_mark_expansion]
    calc
      _ = (∑ x ∈ M, b x ^ 2) + (∑ x ∈ M, b x * (p * mean)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ => by dsimp only [b]; ring
      _ = Q := by rw [← sum_mul, hb, zero_mul, add_zero]
  have hvar : smean M k (fun X => (∑ x ∈ X, b x) ^ 2) = V * Q :=
    smean_sq hkM hb
  have hcs : Q ^ 2 ≤ U * (V * Q) := by
    have hh := expect_mul_sq_le_sq_mul_sq (M.powersetCard k) g (fun X => ∑ x ∈ X, b x)
    change (smean M k (fun X => g X * ∑ x ∈ X, b x)) ^ 2 ≤
      U * smean M k (fun X => (∑ x ∈ X, b x) ^ 2) at hh
    rwa [hcov, hvar] at hh
  have hV0 : 0 ≤ V := by
    have hkk : (k : ℝ) ≤ M.card := by exact_mod_cast hkM
    have hh : (2 : ℝ) ≤ M.card := by exact_mod_cast hn2
    exact div_nonneg (mul_nonneg hk'.le (sub_nonneg.mpr hkk))
      (mul_nonneg hn.le (by linarith))
  have hQ : Q ≤ U * V := by
    by_cases hz : Q = 0
    · rw [hz]; positivity
    · have hpos : 0 < Q := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hz)
      apply (le_of_mul_le_mul_right _ hpos)
      nlinarith only [hcs]
  have hx (x : α) :
      hit x / p - (mean - hit x) / (1 - p) = b x / (p * (1 - p)) := by
    dsimp only [b]
    field_simp
    ring
  have hn1 : 0 < (M.card : ℝ) - 1 := by
    have hh : (2 : ℝ) ≤ M.card := by exact_mod_cast hn2
    linarith
  have hV : V = (M.card : ℝ) * p * (1 - p) / (M.card - 1) := by
    dsimp only [V, p]
    field_simp
  have hden : (k : ℝ) ≤ 4 * (((M.card : ℝ) - 1) * p * (1 - p)) := by
    have hh : (2 : ℝ) ≤ M.card := by exact_mod_cast hn2
    have h₁ := mul_le_mul_of_nonneg_right (show (M.card : ℝ) ≤ 2 * (M.card - 1) by linarith) hp.le
    have h₂ := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - p) by linarith)
      (show 0 ≤ 2 * ((M.card : ℝ) - 1) * p by positivity)
    nlinarith only [hpM, h₁, h₂]
  simp only [hx, div_pow, expect_eq_sum_div_card, ← sum_div]
  calc
    _ ≤ (U * V) / (p * (1 - p)) ^ 2 / M.card :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hQ (sq_nonneg _)) hn.le
    _ = (1 / (((M.card : ℝ) - 1) * p * (1 - p))) * U := by
      rw [hV]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hU
      apply (div_le_div_iff₀ (by positivity) hk').2
      simpa only [one_mul] using hden

/-- The conditional link bound written in terms of the two concrete
experiments. The containing experiment inserts the marked label after
drawing k−1 other labels, and the avoiding experiment draws k labels
from the population with the mark erased. -/
theorem trial_mark_link_conditional_L2 {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (hk : 0 < k) (hhalf : 2 * k ≤ M.card) (g : Finset α → ℝ) :
    (𝔼 x ∈ M,
      (smean (M.erase x) (k - 1) (fun Y => g (insert x Y)) - smean (M.erase x) k g) ^ 2) ≤
        (4 / (k : ℝ)) * smean M k (fun Y => g Y ^ 2) := by
  have he (x : α) (hx : x ∈ M) :
      let p := (k : ℝ) / M.card
      let a := smean M k (fun Y => if x ∈ Y then g Y else 0)
      smean (M.erase x) (k - 1) (fun Y => g (insert x Y)) - smean (M.erase x) k g =
        a / p - (smean M k g - a) / (1 - p) := by
    intro p a
    let D := M.erase x
    have hD : D.card + 1 = M.card := card_erase_add_one hx
    have hk' : k - 1 + 1 = k := by omega
    have hkD : k - 1 ≤ D.card := by omega
    have hxD : x ∉ D := notMem_erase _ _
    have hxM : insert x D = M := insert_erase hx
    have hsample (f : Finset α → ℝ) :
        smean M k f = (1 - p) * smean D k f +
          p * smean D (k - 1) (fun X => f (insert x X)) := by
      have hh := smean_insert hxD hkD f
      rw [hxM, hk'] at hh
      have hkD' : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk'
      have hD' : (D.card : ℝ) + 1 = (M.card : ℝ) := by exact_mod_cast hD
      simpa only [hkD', hD', p] using hh
    have hac : a = p * smean D (k - 1) (fun X => g (insert x X)) := by
      rw [show a = smean M k (fun Y => if x ∈ Y then g Y else 0) by rfl, hsample]
      have hzero : smean D k (fun Y => if x ∈ Y then g Y else 0) = 0 := by
        rw [show smean D k (fun Y => if x ∈ Y then g Y else 0) = smean D k (fun _ => 0) by
          apply smean_congr
          intro Y hYD _
          rw [ite_eq_right (fun hxY => hxD (hYD hxY))]]
        exact smean_const (by omega) 0
      simp [hzero]
    have hm := hsample g
    rw [hac, hm, add_sub_cancel_right]
    have hp0 : 0 < p := div_pos (by exact_mod_cast hk) (by exact_mod_cast (show 0 < M.card by omega))
    have hp1 : p ≤ 1 / 2 := by
      have hn : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
      apply (div_le_iff₀ hn).2
      have hh : (2 : ℝ) * k ≤ M.card := by exact_mod_cast hhalf
      linarith
    have hp1' : 1 - p ≠ 0 := by linarith
    rw [mul_div_cancel_left₀ _ hp0.ne', mul_div_cancel_left₀ _ hp1']
  calc
    _ = (𝔼 x ∈ M,
        ((smean M k (fun Y => if x ∈ Y then g Y else 0)) / ((k : ℝ) / M.card) -
          (smean M k g - smean M k (fun Y => if x ∈ Y then g Y else 0)) /
            (1 - (k : ℝ) / M.card)) ^ 2) :=
      expect_congr rfl fun x hx => by rw [he x hx]
    _ ≤ _ := trial_mark_link_L2 M k hk hhalf g

end Window.Pairs
