module

public import FixedProof.SystemsDef
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Nonlinear
open Finset
noncomputable section

theorem ratioDenom_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < ratioDenom δ x := by
  by_cases hx : x = 0
  · simp [ratioDenom, hx, pow_pos hδ]
  · unfold ratioDenom
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
      (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))

theorem ratioDenom_eq {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) :
    ratioDenom δ x = x ^ 2 := by
  have hsq : δ ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have harg : 1 - x ^ 2 / δ ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hδ), one_mul]
    exact hsq
  simp [ratioDenom, Real.smoothTransition.zero_of_nonpos harg]

theorem radiusMask_zero {δ x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ δ) :
    radiusMask δ x = 0 := by
  unfold radiusMask
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs x, abs_nonneg x]) (by positivity))

theorem radiusMask_one {δ x : ℝ} (hδ : 0 < δ) (hx : 2 * δ ≤ |x|) :
    radiusMask δ x = 1 := by
  unfold radiusMask
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity), one_mul]
  nlinarith [sq_abs x, abs_nonneg x]

theorem mask_nonneg {r : ℕ} (δ α' α : ℝ) (i : Fin r) (x : Fin r → ℝ) :
    0 ≤ mask δ α' α i x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (prod_nonneg fun _ _ => Real.smoothTransition.nonneg _)

theorem mask_le_one {r : ℕ} (δ α' α : ℝ) (i : Fin r) (x : Fin r → ℝ) :
    mask δ α' α i x ≤ 1 := by
  unfold mask
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (prod_nonneg fun _ _ =>
    Real.smoothTransition.nonneg _) (prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
      (fun _ _ => Real.smoothTransition.le_one _))

theorem mask_support {r : ℕ} {δ α' α : ℝ} (hδ : 0 < δ) (hα' : 0 ≤ α')
    (hgap : α' < α) {i : Fin r} {x : Fin r → ℝ} (hm : mask δ α' α i x ≠ 0) :
    δ < |x i| ∧ ∀ j ≠ i, |x j| < α * |x i| := by
  have hrad : δ < |x i| := lt_of_not_ge fun h => hm (by simp [mask, radiusMask_zero hδ h])
  refine ⟨hrad, fun j hj => ?_⟩
  have mem : j ∈ (univ : Finset (Fin r)).erase i := mem_erase.mpr ⟨hj, mem_univ _⟩
  have hden : 0 < α ^ 2 - α' ^ 2 := by nlinarith
  by_contra! h
  have hz : ratioMask δ α' α (x i) (x j) = 0 := by
    unfold ratioMask
    rw [ratioDenom_eq hδ hrad.le]
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    rw [sub_nonpos, le_div_iff₀ (by nlinarith [sq_abs (x i)])]
    calc
      α ^ 2 * x i ^ 2 = (α * |x i|) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ |x j| ^ 2 := by
        have hα0 : 0 ≤ α := hα'.trans hgap.le
        gcongr
      _ = x j ^ 2 := sq_abs _
  apply hm
  unfold mask
  rw [prod_eq_zero mem hz, mul_zero]

theorem mask_one {r : ℕ} {δ α' α : ℝ} (hδ : 0 < δ) (hα' : 0 ≤ α')
    (hgap : α' < α) {i : Fin r} {x : Fin r → ℝ} (hx : 2 * δ ≤ |x i|)
    (hcone : ∀ j ≠ i, |x j| ≤ α' * |x i|) : mask δ α' α i x = 1 := by
  have hr : δ ≤ |x i| := by linarith
  have hden : 0 < α ^ 2 - α' ^ 2 := by nlinarith
  unfold mask
  rw [radiusMask_one hδ hx, one_mul]
  apply prod_eq_one
  intro j hj
  unfold ratioMask
  rw [ratioDenom_eq hδ hr]
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ hden, one_mul]
  have hs : x j ^ 2 ≤ α' ^ 2 * x i ^ 2 := by
    rw [← sq_abs (x j), ← sq_abs (x i), ← mul_pow]
    gcongr
    exact hcone _ (ne_of_mem_erase hj)
  have hd := (div_le_iff₀ (by nlinarith [sq_abs (x i)] : 0 < x i ^ 2)).mpr hs
  linarith

theorem remainderWeight_nonneg {r : ℕ} {δ α' α : ℝ} (hδ : 0 < δ) (hα' : 0 ≤ α')
    (hgap : α' < α) (hα : α < 1) {W : (Fin r → ℝ) → ℝ} (hW : ∀ x, 0 ≤ W x)
    (x : Fin r → ℝ) : 0 ≤ remainderWeight δ α' α W x := by
  classical
  unfold remainderWeight
  apply sub_nonneg.mpr
  by_cases ex : ∃ i, mask δ α' α i x ≠ 0
  · obtain ⟨i, hi⟩ := ex
    have other (j : Fin r) (hj : j ≠ i) : mask δ α' α j x = 0 := by
      by_contra hj'
      have mi := mask_support hδ hα' hgap hi
      have mj := mask_support hδ hα' hgap hj'
      have a := (mi.2 j hj).trans_le (mul_le_of_le_one_left (abs_nonneg _) hα.le)
      have b := (mj.2 i hj.symm).trans_le (mul_le_of_le_one_left (abs_nonneg _) hα.le)
      exact (lt_asymm a b)
    rw [sum_eq_single i]
    · exact mul_le_of_le_one_right (hW x) (mask_le_one δ α' α i x)
    · intro j _ hj
      simp [rowWeight, other j hj]
    · simp
  · push_neg at ex
    simpa [rowWeight, ex] using hW x

theorem continuous_mask {r : ℕ} {δ α' α : ℝ} (hδ : 0 < δ) (i : Fin r) :
    Continuous (mask δ α' α i) := by
  have hd : Continuous (ratioDenom δ) := by
    unfold ratioDenom
    apply Continuous.add (continuous_id.pow 2)
    exact continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_const.sub ((continuous_id.pow 2).div_const _)))
  have denom_ne (x : Fin r → ℝ) : ratioDenom δ (x i) ≠ 0 := (ratioDenom_pos hδ _).ne'
  unfold mask radiusMask ratioMask
  apply Continuous.mul (Real.smoothTransition.continuous.comp
    ((((continuous_apply i).pow 2).sub continuous_const).div_const _))
  apply continuous_finsetProd _ fun j _ => ?_
  apply Real.smoothTransition.continuous.comp
  have hdiv := ((continuous_apply j : Continuous (fun x : Fin r → ℝ => x j)).pow 2).div
    (hd.comp (continuous_apply i)) denom_ne
  exact (continuous_const.sub hdiv).div_const _

theorem continuous_rowWeight {r : ℕ} {δ α' α : ℝ} (hδ : 0 < δ)
    {W : (Fin r → ℝ) → ℝ} (hW : Continuous W) (i : Fin r) :
    Continuous (rowWeight δ α' α W i) :=
  hW.mul (continuous_mask hδ i)

end
end Nonlinear
