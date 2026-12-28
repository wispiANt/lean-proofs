module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Pairs

noncomputable section

/-- The centering estimate in §31.4a. It uses the differences of inclusion
probabilities and a population ℓ² weight norm. -/
theorem designation_centered_bound {α : Type*} (M : Finset α)
    (z w π : α → ℝ) (K : ℝ) (hK : 0 ≤ K) (hz : ∑ x ∈ M, z x = 0)
    (hdiff : ∀ x ∈ M, ∀ y ∈ M, |π x - π y| ≤ K * |w x - w y|) :
    |∑ x ∈ M, z x * π x| ≤
      2 * K * Real.sqrt (∑ x ∈ M, z x ^ 2) * Real.sqrt (∑ x ∈ M, (w x - 1) ^ 2) := by
  let m : ℝ := M.card
  let a (x : α) := |z x|
  let b (x : α) := |w x - 1|
  let Z := Real.sqrt (∑ x ∈ M, z x ^ 2)
  let W := Real.sqrt (∑ x ∈ M, (w x - 1) ^ 2)
  change |∑ x ∈ M, z x * π x| ≤ 2 * K * Z * W
  by_cases hM : M = ∅
  · subst M
    simp [Z, W]
  have hm : 0 < m := by
    change 0 < (M.card : ℝ)
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hM)
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hc : (∑ x ∈ M, a x * b x) ≤ Z * W := by
    simpa [Z, W, a, b, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt M a b
  have ha : (∑ x ∈ M, a x) ≤ Z * Real.sqrt m := by
    simpa [Z, a, m, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt M a (fun _ => 1)
  have hb : (∑ x ∈ M, b x) ≤ W * Real.sqrt m := by
    simpa [W, b, m, sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt M b (fun _ => 1)
  have hprod : (∑ x ∈ M, a x) * (∑ y ∈ M, b y) ≤ m * (Z * W) := by
    calc
      _ ≤ (Z * Real.sqrt m) * (W * Real.sqrt m) :=
        mul_le_mul ha hb (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = m * (Z * W) := by
        rw [show (Z * Real.sqrt m) * (W * Real.sqrt m) = (Real.sqrt m) ^ 2 * (Z * W) by ring,
          Real.sq_sqrt hm.le]
  let A := ∑ x ∈ M, z x * π x
  have hsum : (∑ x ∈ M, ∑ y ∈ M, z x * (π x - π y)) = m * A := by
    simp_rw [mul_sub, sum_sub_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul]
    have he (x : α) : z x * (↑M.card * π x) = m * (z x * π x) := by
      dsimp [m]
      ring
    simp_rw [he]
    rw [← mul_sum, ← sum_mul, hz, zero_mul, sub_zero]
  have hpoint (x : α) (hx : x ∈ M) (y : α) (hy : y ∈ M) :
      |z x * (π x - π y)| ≤ K * (a x * b x + a x * b y) := by
    have htri : |w x - w y| ≤ b x + b y := by
      change |w x - w y| ≤ |w x - 1| + |w y - 1|
      rw [show w x - w y = (w x - 1) - (w y - 1) by ring]
      exact abs_sub _ _
    calc
      _ ≤ a x * (K * |w x - w y|) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hdiff x hx y hy) (abs_nonneg _)
      _ ≤ a x * (K * (b x + b y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hK) (abs_nonneg _)
      _ = _ := by ring
  have hbound : m * |A| ≤ 2 * K * Z * W * m := by
    calc
      _ = |m * A| := by rw [abs_mul, abs_of_pos hm]
      _ ≤ ∑ x ∈ M, ∑ y ∈ M, |z x * (π x - π y)| := by
        rw [← hsum]
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ x ∈ M, ∑ y ∈ M, K * (a x * b x + a x * b y) :=
        sum_le_sum fun x hx => sum_le_sum fun y hy => hpoint x hx y hy
      _ = K * (m * (∑ x ∈ M, a x * b x) + (∑ x ∈ M, a x) * (∑ y ∈ M, b y)) := by
        have hinner (x : α) :
            (∑ y ∈ M, K * (a x * b x + a x * b y)) =
              K * (m * (a x * b x) + a x * ∑ y ∈ M, b y) := by
          rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        simp_rw [hinner]
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul]
      _ ≤ K * (m * (Z * W) + m * (Z * W)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hc hm.le) hprod) hK
      _ = _ := by ring
  rw [mul_comm m |A|] at hbound
  exact le_of_mul_le_mul_right hbound hm

end
end Window.Pairs
