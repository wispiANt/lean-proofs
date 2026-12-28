module

public import Joined.LastTools.SlicePair
public import Joined.Location.RegressionFinite

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

noncomputable section

/-- Orthogonal component of the regression coefficients. -/
def orthogonalRegression (M : Finset α) (k : ℕ) (g : Finset α → ℝ)
    (v : α → ℝ) (x : α) : ℝ :=
  regressionCoeff M k g x -
    ((∑ y ∈ M, regressionCoeff M k g y * v y)/(∑ y ∈ M, v y^2))*v x

theorem orthogonal_regression_centered (M : Finset α) (k : ℕ)
    (hk : 0 < k) (hM : k < M.card) (g : Finset α → ℝ)
    (v : α → ℝ) (hv : ∑ x ∈ M, v x = 0) :
    ∑ x ∈ M, orthogonalRegression M k g v x = 0 := by
  unfold orthogonalRegression
  rw [sum_sub_distrib, ← mul_sum, hv, mul_zero, sub_zero,
    regression_coeff_centered M k hk hM]

theorem orthogonal_regression_pair (M : Finset α) (k : ℕ) (g : Finset α → ℝ)
    (v : α → ℝ) (hv : 0 < ∑ x ∈ M, v x^2) :
    ∑ x ∈ M, orthogonalRegression M k g v x * v x = 0 := by
  simp_rw [orthogonalRegression, sub_mul, mul_assoc, ← sq]
  rw [sum_sub_distrib, ← mul_sum, div_mul_cancel₀ _ hv.ne', sub_self]

theorem orthogonal_regression_cell_constant (M : Finset α) (k : ℕ)
    (g : Finset α → ℝ) (v : α → ℝ) (π : Equiv.Perm α) (hπ : M.map π.toEmbedding = M)
    (hg : ∀ X, g (X.map π.toEmbedding) = g X) (hv : ∀ x, v (π x) = v x)
    (x : α) : orthogonalRegression M k g v (π x) = orthogonalRegression M k g v x := by
  have h := regression_coeff_permutation M k π hπ g x
  simp_rw [hg] at h
  simp only [orthogonalRegression, ← h, hv]

/-- Testing an arbitrary centered orthogonal statistic reduces to the
single normalized orthogonal regression direction, which is cell-constant
for cell-invariant tests. -/
theorem projection_direction_reduction (M : Finset α) (k : ℕ) (hk : 0 < k)
    (hM : k < M.card) (g : Finset α → ℝ) (v w : α → ℝ)
    (hv : ∑ x ∈ M, v x = 0) (hv2 : 0 < ∑ x ∈ M, v x^2)
    (hw : ∑ x ∈ M, w x = 0) (hvw : ∑ x ∈ M, v x*w x = 0)
    (hw2 : vfac M k * ∑ x ∈ M, w x^2 ≤ 1) :
    let R := orthogonalRegression M k g v
    let σ := √(vfac M k * ∑ x ∈ M, R x^2)
    let e := fun x => R x/σ
    (∑ x ∈ M, e x = 0) ∧ (∑ x ∈ M, v x*e x = 0) ∧
      (vfac M k * ∑ x ∈ M, e x^2 ≤ 1) ∧
      (smean M k (fun X => g X * ∑ x ∈ X, w x))^2 ≤
        (smean M k (fun X => g X * ∑ x ∈ X, e x))^2 := by
  intro R σ e
  have hR₀ : ∑ x ∈ M, R x = 0 := orthogonal_regression_centered M k hk hM g v hv
  have hRv : ∑ x ∈ M, R x*v x = 0 := orthogonal_regression_pair M k g v hv2
  have hsc (z : α → ℝ) (hz : ∑ x ∈ M, z x = 0)
      (hzv : ∑ x ∈ M, v x*z x = 0) :
      Real.sqrt (2*Real.pi) * smean M k (fun X => g X * ∑ x ∈ X, z x) =
        ((k : ℝ)/M.card) * ∑ x ∈ M, R x*z x := by
    have h := regression_pairing M k hk hM g z
    dsimp only at h
    rw [hz,mul_zero,mul_zero,sub_zero] at h
    rw [h]
    congr 1
    unfold R orthogonalRegression
    simp_rw [sub_mul, mul_assoc]
    rw [sum_sub_distrib, ← mul_sum, hzv,mul_zero,sub_zero]
  have he0 : ∑ x ∈ M, e x = 0 := by simp only [e, ← sum_div, hR₀, zero_div]
  have hev : ∑ x ∈ M, v x*e x = 0 := by
    simp_rw [e, ← mul_div_assoc, mul_comm (v _)]
    rw [← sum_div, hRv, zero_div]
  have hvf := vfac_pos hk hM
  refine ⟨he0,hev,?_,?_⟩
  · have hnum : 0 ≤ vfac M k * ∑ x ∈ M, R x^2 :=
      mul_nonneg hvf.le (sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [e, div_pow, ← sum_div]
    rw [← mul_div_assoc, Real.sq_sqrt hnum]
    exact div_self_le_one _
  · have hC : 0 < Real.sqrt (2*Real.pi) := by positivity
    have hSq : |∑ x ∈ M, R x*w x|^2 ≤ (∑ x ∈ M, R x^2)*(∑ x ∈ M, w x^2) := by
      rw [sq_abs]
      exact sum_mul_sq_le_sq_mul_sq M R w
    have hp : 0 ≤ (k:ℝ)/M.card := by positivity
    have hpairW := hsc w hw hvw
    have hpairE := hsc e he0 hev
    apply (le_of_mul_le_mul_left ?_ (sq_pos_of_pos hC))
    rw [← mul_pow, ← mul_pow, hpairW, hpairE, mul_pow, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    by_cases hR2 : (∑ x ∈ M, R x^2) = 0
    · rw [hR2,zero_mul, sq_abs] at hSq
      exact hSq.trans (sq_nonneg _)
    · have hR₂ : 0 < ∑ x ∈ M, R x^2 :=
        lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hR2)
      have hS : 0 < σ := Real.sqrt_pos.mpr (mul_pos hvf hR₂)
      have hσ₂ : σ^2 = vfac M k * ∑ x ∈ M, R x^2 := Real.sq_sqrt (mul_pos hvf hR₂).le
      simp_rw [e, ← mul_div_assoc, ← sq]
      rw [← sum_div, div_pow, hσ₂]
      apply (le_div_iff₀ (mul_pos hvf hR₂)).2
      rw [sq_abs] at hSq
      calc
        _ ≤ ((∑ x ∈ M, R x^2)*(∑ x ∈ M, w x^2))*(vfac M k * ∑ x ∈ M, R x^2) :=
          mul_le_mul_of_nonneg_right hSq (mul_pos hvf hR₂).le
        _ = (∑ x ∈ M, R x^2)^2 * (vfac M k * ∑ x ∈ M, w x^2) := by ring
        _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hw2

end
end Location
