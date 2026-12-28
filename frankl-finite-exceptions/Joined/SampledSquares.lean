module

public import Joined.DesignationSquare
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools

namespace Window.Pairs
noncomputable section

/-- The fluctuation of the sampled square sum in §32.6(1).
When (k/m=O(1/r)) and the population square sum is (O(r S^2)),
this gives the asserted (O(S)) bound in L². -/
theorem sample_square_sum_variance {α : Type*} [DecidableEq α]
    (M : Finset α) (k : ℕ) (hk : k ≤ M.card) (hM : 2 ≤ M.card)
    (c : α → ℝ) (L : ℝ) (hL : 0 ≤ L) (hcoeff : ∀ x ∈ M, |c x| ≤ L) :
    let Q := ∑ x ∈ M, c x ^ 2
    smean M k (fun A => ((∑ x ∈ A, c x ^ 2) - (k : ℝ) / M.card * Q) ^ 2) ≤
      2 * ((k : ℝ) / M.card) * L ^ 2 * Q := by
  let Q := ∑ x ∈ M, c x ^ 2
  let z (x : α) := c x ^ 2 - labelAverage M (fun y => c y ^ 2)
  obtain ⟨hz, _, hzSq⟩ := designation_centered_square M c L hL hcoeff
  change (∑ x ∈ M, z x) = 0 at hz
  change (∑ x ∈ M, z x ^ 2) ≤ L ^ 2 * Q at hzSq
  have hsum (A : Finset α) (_ : A ⊆ M) (hA : A.card = k) :
      ((∑ x ∈ A, c x ^ 2) - (k : ℝ) / M.card * Q) ^ 2 = (∑ x ∈ A, z x) ^ 2 := by
    simp only [z, sum_sub_distrib, sum_const, nsmul_eq_mul, hA, labelAverage, Q]
    ring
  change smean M k _ ≤ _
  rw [smean_congr hsum, smean_sq hk hz]
  have hM' : (2 : ℝ) ≤ M.card := by exact_mod_cast hM
  have hm : 0 < (M.card : ℝ) := by linarith
  have hm' : 0 < (M.card : ℝ) - 1 := by linarith
  have hk' : (k : ℝ) ≤ M.card := by exact_mod_cast hk
  have hK : 0 ≤ (k : ℝ) * ((M.card : ℝ) - k) / ((M.card : ℝ) * ((M.card : ℝ) - 1)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk')) (mul_nonneg hm.le hm'.le)
  have hcomp : ((M.card : ℝ) - k) / ((M.card : ℝ) - 1) ≤ 2 := by
    apply (div_le_iff₀ hm').2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ ((k : ℝ) * ((M.card : ℝ) - k) / ((M.card : ℝ) * ((M.card : ℝ) - 1))) * (L ^ 2 * Q) :=
      mul_le_mul_of_nonneg_left hzSq hK
    _ = (((M.card : ℝ) - k) / ((M.card : ℝ) - 1)) * ((k : ℝ) / M.card) * (L ^ 2 * Q) := by
      rw [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := by
      have hQ : 0 ≤ Q := sum_nonneg fun x _ => sq_nonneg (c x)
      have hp : 0 ≤ (k : ℝ) / M.card := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcomp hp) (mul_nonneg (sq_nonneg L) hQ)

end
end Window.Pairs
