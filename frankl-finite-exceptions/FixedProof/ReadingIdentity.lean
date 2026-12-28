module

public import FixedProof.GaussianCrossReadout

@[expose] public section

open Finset MeasureTheory

namespace Nonlinear
noncomputable section

variable {r : ℕ}

/-- Before taking conditional means, the sum of the systems has one
distinguished penalty and one cross penalty for each other cone. -/
theorem reading_pointwise (C₀ δ α' α : ℝ) (i : Fin r) (W : (Fin r → ℝ) → ℝ)
    (z : ℝ) (x : Fin r → ℝ) :
    linearSystem δ α' α W z x + (∑ l, nonlinearSystem C₀ δ α' α W l i z x) =
      z * W x + rowWeight δ α' α W i x * penalty C₀ (x i) (z - x i) -
        ∑ l ∈ univ.erase i, rowWeight δ α' α W l x *
          penalty C₀ (x l) (-((r : ℝ) - 1) * (z - x i)) / ((r : ℝ) - 1) := by
  unfold linearSystem remainderWeight nonlinearSystem
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  simp only [ite_true, mul_add]
  have h (l : Fin r) (hl : l ∈ univ.erase i) :
      rowWeight δ α' α W l x *
        (if i = l then z + penalty C₀ (x l) (z - x i)
         else z - penalty C₀ (x l) (-((r : ℝ) - 1) * (z - x i)) / ((r : ℝ) - 1)) =
      rowWeight δ α' α W l x * z - rowWeight δ α' α W l x *
        penalty C₀ (x l) (-((r : ℝ) - 1) * (z - x i)) / ((r : ℝ) - 1) := by
    rw [if_neg (ne_of_mem_erase hl).symm, mul_sub, mul_div_assoc]
  rw [sum_congr rfl h, sum_sub_distrib, ← sum_mul]
  ring

set_option maxHeartbeats 600000 in
theorem rowPenalty_integrable (hr : 2 ≤ r) {δ α' α C₀ : ℝ} (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (i j l : Fin r) {a κ Q : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
    (hQ : 0 ≤ Q) (hq : 4 * a * Q ≤ 1 / 2) (y e : ℝ) :
    Integrable (fun g => rowWeight δ α' α (matchedWeight j a κ Q) l (fill i Q y g) *
      penalty C₀ (fill i Q y g l) e) (standardLaw r) := by
  let B := 3 * C₀
  let K := 2 * scalarWeight r a y * Real.exp B * e ^ 2
  have cx : Continuous (fun g => fill i Q y g l) :=
    (continuous_apply l).comp (continuous_fill i Q y)
  let arg : (Fin r → ℝ) → ℝ × ℝ := fun g => (fill i Q y g l, e)
  have carg : Continuous arg := cx.prodMk continuous_const
  have cP : Continuous ((fun p : ℝ × ℝ => penalty C₀ p.1 p.2) ∘ arg) :=
    Continuous.comp (continuous_penalty C₀) carg
  have cW := (continuous_rowWeight (α' := α') (α := α) hδ (matchedWeight_continuous j a κ Q) l).comp
    (continuous_fill i Q y)
  refine ((integrable_exp_fill (i := i) (l := l) Q y B).const_mul K).mono'
    (cW.mul cP).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  have W0 := matchedWeight_nonneg hr j ha hκ' hQ hq (fill i Q y g)
  have Wcap := matchedWeight_cap hr i j ha hκ hQ hq y g
  have hW := (mul_le_of_le_one_right W0 (mask_le_one δ α' α l (fill i Q y g))).trans Wcap
  have χ0 := penalty_nonneg hC₀ (fill i Q y g l) e
  unfold rowWeight
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg W0 (mask_nonneg δ α' α l _)) χ0)]
  calc
    _ ≤ (2 * scalarWeight r a y) * (Real.exp B * Real.exp (B * |fill i Q y g l|) * e ^ 2) :=
      mul_le_mul hW (penalty_quadratic hC₀ _ _) χ0 (by unfold scalarWeight; positivity)
    _ = _ := by unfold K; ring

theorem rowWeight_integrable (hr : 2 ≤ r) {δ α' α : ℝ} (hδ : 0 < δ)
    (i j l : Fin r) {a κ Q : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
    (hQ : 0 ≤ Q) (hq : 4 * a * Q ≤ 1 / 2) (y : ℝ) :
    Integrable (fun g => rowWeight δ α' α (matchedWeight j a κ Q) l (fill i Q y g))
      (standardLaw r) := by
  let W := matchedWeight j a κ Q
  refine (integrable_const (2 * scalarWeight r a y)).mono'
    ((continuous_rowWeight hδ (matchedWeight_continuous j a κ Q) l).comp
      (continuous_fill i Q y)).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  have W0 := matchedWeight_nonneg hr j ha hκ' hQ hq (fill i Q y g)
  unfold rowWeight
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg W0 (mask_nonneg δ α' α l _))]
  exact (mul_le_of_le_one_right W0 (mask_le_one δ α' α l (fill i Q y g))).trans
    (matchedWeight_cap hr i j ha hκ hQ hq y g)

theorem reading_identity (hr : 2 ≤ r) {δ α' α C₀ : ℝ} (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (i j : Fin r) {a κ Q : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
    (hQ : 0 ≤ Q) (hq : 4 * a * Q ≤ 1 / 2) (y z : ℝ) :
    let W := matchedWeight j a κ Q
    barP i Q (linearSystem δ α' α W z) y +
      (∑ l, barP i Q (nonlinearSystem C₀ δ α' α W l i z) y) =
      z * (scalarWeight r a y - κ * scalarWeight r (4 * a) y) +
        distinguishedMean δ α' α i Q W y * penalty C₀ y (z - y) -
          crossMean C₀ δ α' α i Q W y z := by
  intro W
  let μ := standardLaw r
  let x := fill i Q y
  let b := (r : ℝ) - 1
  let U := rowWeight δ α' α W
  let L := fun g => linearSystem δ α' α W z (x g)
  let N := fun l g => nonlinearSystem C₀ δ α' α W l i z (x g)
  let D := fun l g => U l (x g) * penalty C₀ (x g l) (-b * (z - y)) / b
  have U_int (l : Fin r) : Integrable (fun g => U l (x g)) μ :=
    rowWeight_integrable hr hδ i j l ha hκ hκ' hQ hq y
  have W_int : Integrable (fun g => W (x g)) μ := by
    have hq' : a * Q ≤ 1 / 2 := by nlinarith [mul_nonneg ha hQ]
    exact (normalized_integrable hr i j ha hQ hq' y).sub
      ((normalized_integrable hr i j (by positivity) hQ hq y).const_mul κ)
  have D_int (l : Fin r) : Integrable (D l) μ :=
    (rowPenalty_integrable hr hδ hC₀ i j l ha hκ hκ' hQ hq y (-b * (z - y))).div_const _
  have L_int : Integrable L μ :=
    (W_int.sub (integrable_finsetSum _ fun l _ => U_int l)).mul_const z
  have N_int (l : Fin r) : Integrable (N l) μ := by
    by_cases hl : l = i
    · subst l
      have h : N i = fun g => U i (x g) * (z + penalty C₀ y (z - y)) := by
        ext g; simp [N, nonlinearSystem, U, x, fill_self]
      rw [h]
      exact (U_int i).mul_const _
    · have h : N l = fun g => U l (x g) * z - D l g := by
        ext g
        have hl' : i ≠ l := Ne.symm hl
        simp only [N, nonlinearSystem, U, x, D, b, fill_self, if_neg hl', mul_sub, mul_div_assoc]
      rw [h]
      exact ((U_int l).mul_const _).sub (D_int l)
  change (∫ g, L g ∂μ) + (∑ l, ∫ g, N l g ∂μ) = _
  rw [← integral_finsetSum _ (fun l _ => N_int l), ← integral_add L_int
    (integrable_finsetSum _ fun l _ => N_int l)]
  have eh (g : Fin r → ℝ) :
      L g + (∑ l, N l g) = z * W (x g) + U i (x g) * penalty C₀ y (z - y) -
        ∑ l ∈ univ.erase i, D l g := by
    simpa only [L, N, D, U, x, b, fill_self] using reading_pointwise C₀ δ α' α i W z (x g)
  simp_rw [eh]
  let f₁ := fun g => z * W (x g)
  let f₂ := fun g => U i (x g) * penalty C₀ y (z - y)
  let f₃ := fun g => ∑ l ∈ univ.erase i, D l g
  have fi₁ : Integrable f₁ μ := W_int.const_mul _
  have fi₂ : Integrable f₂ μ := (U_int i).mul_const _
  have fi₃ : Integrable f₃ μ := integrable_finsetSum _ fun l _ => D_int l
  change (∫ g, (f₁ + f₂) g - f₃ g ∂μ) = _
  rw [integral_sub (fi₁.add fi₂) fi₃]
  simp only [Pi.add_apply]
  rw [integral_add fi₁ fi₂]
  unfold f₁ f₂ f₃
  rw [integral_const_mul, integral_mul_const, integral_finsetSum _ (fun l _ => D_int l)]
  have hc : crossMean C₀ δ α' α i Q W y z = ∑ l ∈ univ.erase i, ∫ g, D l g ∂μ := by
    simp [crossMean, barP, D, U, x, μ, standardLaw, b, fill_self]
  rw [hc]
  have ew : (∫ g, W (x g) ∂μ) = barP i Q (matchedWeight j a κ Q) y := rfl
  have eu : (∫ g, U i (x g) ∂μ) = distinguishedMean δ α' α i Q W y := rfl
  rw [ew, eu, matchedWeight_mean hr i j ha hQ hq]

end
end Nonlinear
