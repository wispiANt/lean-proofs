module

public import Joined.LastTools.Moments
public import Joined.PairDefinitions

@[expose] public section

open Finset LastTools

namespace Window.Pairs

noncomputable section

/-- Exact conditional split formulas in §32.6(1), before replacing the
conditional Gaussian parameters by their deterministic approximations.
Given the union M, the first row is the uniform k-subset X of M. -/
theorem conditional_split_moments {α : Type*} [DecidableEq α] (M : Finset α)
    (c : α → ℝ) (k : ℕ) (hk : k ≤ M.card) (P : ℝ) :
    let m := ((2 : ℝ) * k - M.card) * (∑ x ∈ M, c x) / ((M.card : ℝ) * P)
    let X (A : Finset α) := ((2 : ℝ) * (∑ x ∈ A, c x) - ∑ x ∈ M, c x) / P
    smean M k X = m ∧
      smean M k (fun A => (X A - m) ^ 2) =
        4 * (k : ℝ) * ((M.card : ℝ) - k) /
          ((M.card : ℝ) * ((M.card : ℝ) - 1) * P ^ 2) *
        ∑ x ∈ M, (c x - labelAverage M c) ^ 2 := by
  let m := ((2 : ℝ) * k - M.card) * (∑ x ∈ M, c x) / ((M.card : ℝ) * P)
  let X (A : Finset α) := ((2 : ℝ) * (∑ x ∈ A, c x) - ∑ x ∈ M, c x) / P
  change smean M k X = m ∧ _
  by_cases hM : M = ∅
  · subst M
    have : k = 0 := by simpa using hk
    subst k
    simp [smean_eq, X, m]
  have hM' : (M.card : ℝ) ≠ 0 := by
    exact_mod_cast (fun h => hM (card_eq_zero.mp h))
  let cc (x : α) := c x - labelAverage M c
  have hc : ∑ x ∈ M, cc x = 0 := by
    simp only [cc, sum_sub_distrib, sum_const, nsmul_eq_mul, labelAverage]
    field_simp [hM']
    ring
  have hmean : smean M k X = m := by
    simp only [X, div_eq_mul_inv]
    simp_rw [mul_comm _ (P⁻¹)]
    rw [smean_mul_left, smean_sub, smean_mul_left, smean_linear hk, smean_const hk]
    unfold m
    by_cases hP : P = 0
    · simp [hP]
    · field_simp [hM', hP]
  refine ⟨hmean, ?_⟩
  change smean M k (fun A => (X A - m) ^ 2) = _
  have hcenter (A : Finset α) (_ : A ⊆ M) (hA : A.card = k) :
      (X A - m) ^ 2 = (4 / P ^ 2) * (∑ x ∈ A, cc x) ^ 2 := by
    simp only [X, m, cc, labelAverage, sum_sub_distrib, sum_const, nsmul_eq_mul, hA]
    by_cases hP : P = 0
    · simp [hP]
    · field_simp [hM', hP]
      ring
  rw [smean_congr hcenter, smean_mul_left, smean_sq hk hc]
  change (4 / P ^ 2) * (_ * ∑ x ∈ M, cc x ^ 2) = _ * ∑ x ∈ M, cc x ^ 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exact complement-sampling formulas in §32.6(1). The population is
centered before the first row is removed. -/
theorem conditional_partner_moments {α : Type*} [DecidableEq α] (M B : Finset α)
    (hB : B ⊆ M) (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0)
    (l : ℕ) (hl : l ≤ (M \ B).card) (P : ℝ) :
    let N := M \ B
    let m := -(l : ℝ) * (∑ x ∈ B, c x) / ((N.card : ℝ) * P)
    let Y (A : Finset α) := (∑ x ∈ A, c x) / P
    smean N l Y = m ∧
      smean N l (fun A => (Y A - m) ^ 2) =
        (l : ℝ) * ((N.card : ℝ) - l) / ((N.card : ℝ) * ((N.card : ℝ) - 1) * P ^ 2) *
        ∑ x ∈ N, (c x - labelAverage N c) ^ 2 := by
  let N := M \ B
  let Y (A : Finset α) := (∑ x ∈ A, c x) / P
  let m := -(l : ℝ) * (∑ x ∈ B, c x) / ((N.card : ℝ) * P)
  have hcN : ∑ x ∈ N, c x = -(∑ x ∈ B, c x) := by
    dsimp [N]
    have h := sum_sdiff (f := c) hB
    linarith
  let X (A : Finset α) := ((2 : ℝ) * (∑ x ∈ A, c x) - ∑ x ∈ N, c x) / P
  let mX := ((2 : ℝ) * l - N.card) * (∑ x ∈ N, c x) / ((N.card : ℝ) * P)
  obtain ⟨hmX, hvX⟩ := conditional_split_moments N c l hl P
  change smean N l Y = m ∧ _
  by_cases hN : N = ∅
  · have h : l ≤ N.card := hl
    have hzero : N.card = 0 := congrArg Finset.card hN
    have : l = 0 := Nat.eq_zero_of_le_zero (hzero ▸ h)
    subst l
    simp [smean_eq, Y, m, hN]
  have hN' : (N.card : ℝ) ≠ 0 := by exact_mod_cast (fun h => hN (card_eq_zero.mp h))
  have hmean : smean N l Y = m := by
    simp only [Y, div_eq_mul_inv]
    simp_rw [mul_comm _ (P⁻¹)]
    rw [smean_mul_left, smean_linear hl, hcN]
    unfold m
    ring
  refine ⟨hmean, ?_⟩
  change smean N l (fun A => (Y A - m) ^ 2) = _
  have ha (A : Finset α) :
      (Y A - m) ^ 2 = (1 / 4) * (X A - mX) ^ 2 := by
    simp only [Y, X, m, mX, hcN]
    by_cases hP : P = 0
    · simp [hP]
    · field_simp [hN', hP]
      ring
  simp_rw [ha]
  rw [smean_mul_left]
  change smean N l X = mX at hmX
  rw [hvX]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end Window.Pairs
