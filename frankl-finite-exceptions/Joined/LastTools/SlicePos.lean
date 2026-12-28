module

public import Joined.LastTools.SliceNormal

@[expose] public section

/-!
# The mean of the positive part of `c(X)`: Lemma 21 (b)
-/

open Finset

namespace LastTools

variable {α : Type*} [DecidableEq α] {M : Finset α} {k : ℕ}

lemma smean_abs_sV_sub (hk0 : 0 < k) (hk : k < M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0) :
    smean M k (fun X => |sV M k c X - vfac M k * ∑ x ∈ M, c x ^ 2|) ≤
      √(vfac M k) * (√(∑ x ∈ M, c x ^ 4) + 4 * ((∑ x ∈ M, c x ^ 2) / M.card)) := by
  have hv := vfac_pos hk0 hk
  have h1 := smean_sV_sub_sq hk0 hk hc
  have hp := exPair hk0 hk hc 1
  have h4 : 0 ≤ ∑ x ∈ M, c x ^ 4 := sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ x ∈ M, c x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← sum_trip_fst hk0 hk]
  refine hp.cs_one (fun T => sV M k c T.1 - vfac M k * ∑ x ∈ M, c x ^ 2) (by positivity) ?_
  rw [sum_trip_fst hk0 hk (fun X => (sV M k c X - vfac M k * ∑ x ∈ M, c x ^ 2) ^ 2)]
  refine h1.trans ?_
  rw [mul_pow, Real.sq_sqrt hv.le]
  refine mul_le_mul_of_nonneg_left ?_ hv.le
  have e := Real.sq_sqrt h4
  have h5 : 0 ≤ (∑ x ∈ M, c x ^ 2) / M.card := by positivity
  have h6 := mul_nonneg (Real.sqrt_nonneg (∑ x ∈ M, c x ^ 4)) h5
  nlinarith [sq_nonneg ((∑ x ∈ M, c x ^ 2) / M.card)]

/-- **Lemma 21 (b)**, in homogeneous form, for every `‖c‖ > 0` and every `k ≤ |M|`. `φ(0) = 1/√(2π)`. -/
theorem slice_posPart (hk : k ≤ M.card) {c : α → ℝ} (hc : ∑ x ∈ M, c x = 0)
    (hc0 : 0 < ∑ x ∈ M, c x ^ 2) :
    |smean M k (fun X => max (∑ x ∈ X, c x) 0) - √(vfac M k * ∑ x ∈ M, c x ^ 2) * phi 0| ≤
      2 * ((√(∑ x ∈ M, c x ^ 4) + (∑ x ∈ M, c x ^ 2) / M.card) / √(∑ x ∈ M, c x ^ 2) +
        (∑ x ∈ M, |c x| ^ 3) / ∑ x ∈ M, c x ^ 2) := by
  set N2 : ℝ := ∑ x ∈ M, c x ^ 2 with hN2
  set C4 : ℝ := ∑ x ∈ M, c x ^ 4
  set C3 : ℝ := ∑ x ∈ M, |c x| ^ 3 with hC3
  have hC3' : 0 ≤ C3 := sum_nonneg fun _ _ => by positivity
  have hRHS : 0 ≤ 2 * ((√C4 + N2 / M.card) / √N2 + C3 / N2) := by positivity
  -- the trivial cases `k = 0`, `k = |M|`
  have triv : vfac M k = 0 → (∀ X ⊆ M, X.card = k → ∑ x ∈ X, c x = 0) →
      |smean M k (fun X => max (∑ x ∈ X, c x) 0) - √(vfac M k * N2) * phi 0| ≤
        2 * ((√C4 + N2 / M.card) / √N2 + C3 / N2) := by
    intro h1 h2
    have : smean M k (fun X => max (∑ x ∈ X, c x) 0) = 0 :=
      (smean_congr fun X hX hXk => by rw [h2 X hX hXk, max_self]).trans (smean_const hk 0)
    rw [this, h1]; simpa using hRHS
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact triv (by simp [vfac]) fun X _ hX => by rw [card_eq_zero.1 hX, sum_empty]
  rcases hk.eq_or_lt with h | hk
  · exact triv (by simp [vfac, h]) fun X hX hXk => by
      rw [eq_of_subset_of_card_le hX (by omega), hc]
  have hv := vfac_pos hk0 hk
  set s : ℝ := √(vfac M k * N2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = vfac M k * N2 := Real.sq_sqrt (by positivity)
  have hs' : s = √(vfac M k) * √N2 := Real.sqrt_mul hv.le _
  have hsv := Real.sqrt_pos.2 hv
  have hsn := Real.sqrt_pos.2 hc0
  have hp := exPair hk0 hk hc s
  have h1 := hp.smooth hasDerivAt_posS posS'_lip (by norm_num) (sum_trip_cube hk0 hk c hs0)
  rw [sum_trip_fst hk0 hk (fun X => (∑ x ∈ X, c x) / s * posS ((∑ x ∈ X, c x) / s)),
    sum_trip_fst hk0 hk (fun X => sV M k c X / s ^ 2 * posS' ((∑ x ∈ X, c x) / s))] at h1
  have h2 : smean M k (fun X => max (∑ x ∈ X, c x) 0) - s * phi 0 =
      -(s * (smean M k (fun X => (∑ x ∈ X, c x) / s * posS ((∑ x ∈ X, c x) / s)) -
        smean M k (fun X => sV M k c X / s ^ 2 * posS' ((∑ x ∈ X, c x) / s)))) -
      1 / s * smean M k (fun X => (sV M k c X - vfac M k * N2) *
        posS' ((∑ x ∈ X, c x) / s)) := by
    rw [← smean_sub, ← smean_mul_left, ← smean_mul_left]
    have : s * phi 0 = smean M k (fun _ => s * phi 0) := (smean_const hk.le _).symm
    rw [this, ← smean_sub]
    have hn : ∀ a b : ℝ, -a - b = -1 * (a + b) := fun a b => by ring
    rw [hn, ← smean_add, ← smean_mul_left]
    refine smean_congr fun X _ _ => ?_
    have h3 := posS_eq ((∑ x ∈ X, c x) / s)
    have h4 : max (∑ x ∈ X, c x) 0 = s * max ((∑ x ∈ X, c x) / s) 0 := by
      rw [mul_max_of_nonneg _ _ hs0.le, mul_div_cancel₀ _ hs0.ne', mul_zero]
    rw [h4, show max ((∑ x ∈ X, c x) / s) 0 = posS' ((∑ x ∈ X, c x) / s) -
      (∑ x ∈ X, c x) / s * posS ((∑ x ∈ X, c x) / s) + phi 0 by linarith, ← hs2]
    field_simp
    ring
  have h3 : |smean M k (fun X => (sV M k c X - vfac M k * N2) * posS' ((∑ x ∈ X, c x) / s))| ≤
      0.4 * (√(vfac M k) * (√C4 + 4 * (N2 / M.card))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (smean_abs_sV_sub hk0 hk hc) (by norm_num))
    rw [← smean_mul_left]
    refine (abs_expect_le _ _).trans (smean_mono fun X _ _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_posS'_le _) (abs_nonneg _)
  rw [h2]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos (by positivity : 0 < 1 / s)]
  have h4 := mul_le_mul_of_nonneg_left h1 hs0.le
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / s)
  refine (add_le_add h4 h5).trans ?_
  have e1 : s * (1 / 2 / 2 * (4 * vfac M k * C3 / s ^ 3)) = C3 / N2 := by
    have : s * (1 / 2 / 2 * (4 * vfac M k * C3 / s ^ 3)) = vfac M k * C3 / s ^ 2 := by
      field_simp; norm_num
    rw [this, hs2]; field_simp
  have e2 : 1 / s * (0.4 * (√(vfac M k) * (√C4 + 4 * (N2 / M.card)))) =
      0.4 * ((√C4 + 4 * (N2 / M.card)) / √N2) := by
    rw [hs']; field_simp
  rw [e1, e2]
  have h6 : 0 ≤ √C4 := Real.sqrt_nonneg _
  have h7 : 0 ≤ N2 / M.card := by positivity
  have h8 : (√C4 + 4 * (N2 / M.card)) / √N2 ≤ 4 * ((√C4 + N2 / M.card) / √N2) := by
    have : 4 * ((√C4 + N2 / M.card) / √N2) = (4 * (√C4 + N2 / M.card)) / √N2 := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) hsn.le
  have h9 : 0 ≤ C3 / N2 := by positivity
  linarith [show 0 ≤ (√C4 + N2 / M.card) / √N2 by positivity]

end LastTools
