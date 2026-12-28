module

public import FixedProof.ChargeVariation
public import FixedProof.ReadingIdentity

@[expose] public section

open Finset MeasureTheory

namespace Nonlinear
noncomputable section

variable {r : ℕ}

theorem fill_lipschitz_score (hr : 2 ≤ r) (i : Fin r)
    (Q y v : ℝ) (g : Fin r → ℝ) :
    ‖fill i Q y g - fill i Q v g‖ ≤ |y - v| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg (y - v))).mpr
  intro l
  rw [Real.norm_eq_abs]
  by_cases h : l = i
  · simp [fill, h]
  · let b := (r : ℝ) - 1
    have rb : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have b1 : 1 ≤ b := by unfold b; linarith
    have b0 : 0 < b := lt_of_lt_of_le zero_lt_one b1
    have heq : (fill i Q y g - fill i Q v g) l = -(y - v) / b := by
      simp only [Pi.sub_apply, fill, ite_eq_right h, b]
      rw [sub_eq_add_neg]
      ring
    rw [heq, abs_div, abs_neg, abs_of_pos b0]
    exact div_le_self (abs_nonneg _) b1

private theorem penaltyKernel_integrable (hr : 2 ≤ r) (i l k : Fin r)
    {C₀ δ α' α a κ Q : ℝ} (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4) (hQ : 0 ≤ Q)
    (hq : 4 * a * Q ≤ 1 / 2) (y z : ℝ) :
    Integrable (fun g => penaltyKernel C₀ δ α' α (matchedWeight k a κ Q) l i z
      (fill i Q y g)) (standardLaw r) := by
  let W := matchedWeight k a κ Q
  by_cases h : i = l
  · subst l
    have eq : (fun g => penaltyKernel C₀ δ α' α W i i z (fill i Q y g)) =
        fun g => rowWeight δ α' α W i (fill i Q y g) * penalty C₀ y (z - y) := by
      funext g
      simp only [penaltyKernel, nonlinearSystem, ite_true, fill_self]
      ring
    change Integrable (fun g => penaltyKernel C₀ δ α' α W i i z (fill i Q y g)) (standardLaw r)
    rw [eq]
    exact (rowWeight_integrable hr hδ i k i ha hκ hκ' hQ hq y).mul_const _
  · let b := (r : ℝ) - 1
    have eq : (fun g => penaltyKernel C₀ δ α' α W l i z (fill i Q y g)) =
        fun g => -(rowWeight δ α' α W l (fill i Q y g) *
          penalty C₀ ((fill i Q y g) l) (-b * (z - y)) / b) := by
      funext g
      simp only [penaltyKernel, nonlinearSystem, ite_eq_right h, fill_self, b]
      rw [mul_div_assoc]
      ring
    change Integrable (fun g => penaltyKernel C₀ δ α' α W l i z (fill i Q y g)) (standardLaw r)
    rw [eq]
    exact ((rowPenalty_integrable hr hδ hC₀ i k l ha hκ hκ' hQ hq y (-b * (z - y))).div_const _).neg

/-- Replacement of the conditioned score in one of the nonlinear row
charges. The constant is independent of the contrast variance and rate. -/
theorem conditioned_kernel_variation (hr : 2 ≤ r) (i l : Fin r)
    {aMin aMax C₀ δ α' α : ℝ} (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ Q : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      0 ≤ Q → 4 * a * Q ≤ 1 / 2 → ∀ k : Fin r, ∀ z y v : ℝ,
      let F := penaltyKernel C₀ δ α' α (matchedWeight k a κ Q) l i z
      |barP i Q F y - barP i Q F v| ≤ C * |y - v| * (|z - v| + |y - v|) := by
  obtain ⟨C, C0, hC⟩ := penaltyKernel_variation hr l i (aMax := aMax)
    (α' := α') (α := α) hmin hδ hC₀
  refine ⟨C, C0, ?_⟩
  intro a κ Q ha ha' hκ hκ' hQ hq k z y v F
  have intY := penaltyKernel_integrable (α' := α') (α := α) hr i l k hδ hC₀ (hmin.le.trans ha) hκ hκ' hQ hq y z
  have intV := penaltyKernel_integrable (α' := α') (α := α) hr i l k hδ hC₀ (hmin.le.trans ha) hκ hκ' hQ hq v z
  change |(∫ g, F (fill i Q y g) ∂standardLaw r) -
    ∫ g, F (fill i Q v g) ∂standardLaw r| ≤ _
  rw [← integral_sub intY intV]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    _ ≤ ∫ _ : Fin r → ℝ, C * |y - v| * (|z - v| + |y - v|) ∂standardLaw r := by
      apply integral_mono (intY.sub intV).abs (integrable_const _)
      intro g
      have H := hC ha ha' hκ hκ' hQ hq k z (fill i Q y g) (fill i Q v g)
      rw [fill_self, fill_self] at H
      exact H (fill_lipschitz_score hr i Q y v g)
    _ = _ := by simp


private theorem conditioned_charge_sum (i : Fin r) (Q y z C₀ δ α' α : ℝ)
    (W : (Fin r → ℝ) → ℝ) :
    (∑ l : Fin r, barP i Q (penaltyKernel C₀ δ α' α W l i z) y) =
      distinguishedMean δ α' α i Q W y * penalty C₀ y (z - y) -
        crossMean C₀ δ α' α i Q W y z := by
  let b := (r : ℝ) - 1
  have hdiag : barP i Q (penaltyKernel C₀ δ α' α W i i z) y =
      distinguishedMean δ α' α i Q W y * penalty C₀ y (z - y) := by
    unfold distinguishedMean barP
    have eq (g : Fin r → ℝ) : penaltyKernel C₀ δ α' α W i i z (fill i Q y g) =
        rowWeight δ α' α W i (fill i Q y g) * penalty C₀ y (z - y) := by
      simp only [penaltyKernel, nonlinearSystem, ite_true, fill_self]
      ring
    simp_rw [eq]
    rw [integral_mul_const]
  have hoff (l : Fin r) (hl : l ∈ univ.erase i) :
      barP i Q (penaltyKernel C₀ δ α' α W l i z) y =
        -barP i Q (fun x => rowWeight δ α' α W l x * penalty C₀ (x l) (-b * (z - x i)) / b) y := by
    have hi := (ne_of_mem_erase hl).symm
    unfold barP
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with g
    simp only [penaltyKernel, nonlinearSystem, ite_eq_right hi, b, mul_div_assoc]
    ring
  rw [← sum_erase_add _ _ (mem_univ i), hdiag]
  have hsum :
      (∑ l ∈ univ.erase i, barP i Q (penaltyKernel C₀ δ α' α W l i z) y) =
        ∑ l ∈ univ.erase i, -barP i Q
          (fun x => rowWeight δ α' α W l x * penalty C₀ (x l) (-b * (z - x i)) / b) y :=
    sum_congr rfl hoff
  rw [hsum, sum_neg_distrib]
  unfold crossMean
  ring

/-- The complete nonlinear Gaussian charge, combining the positive
distinguished term and the negative cross contribution, obeys the
score-replacement modulus. -/
theorem conditioned_charge_variation (hr : 2 ≤ r) (i : Fin r)
    {aMin aMax C₀ δ α' α : ℝ} (hmin : 0 < aMin) (hδ : 0 < δ) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ Q : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      0 ≤ Q → 4 * a * Q ≤ 1 / 2 → ∀ k : Fin r, ∀ z y v : ℝ,
      let W := matchedWeight k a κ Q
      let N := fun y => distinguishedMean δ α' α i Q W y * penalty C₀ y (z - y) -
        crossMean C₀ δ α' α i Q W y z
      |N y - N v| ≤ C * |y - v| * (|z - v| + |y - v|) := by
  choose B B0 hB using fun l : Fin r => conditioned_kernel_variation hr i l
    (aMax := aMax) (α' := α') (α := α) hmin hδ hC₀
  let C := ∑ l : Fin r, B l
  have Cpos : 0 < C := (B0 i).trans_le (single_le_sum (f := B) (fun l _ => (B0 l).le) (mem_univ i))
  refine ⟨C, Cpos, ?_⟩
  intro a κ Q ha ha' hκ hκ' hQ hq k z y v W N
  have ey : N y = ∑ l : Fin r, barP i Q (penaltyKernel C₀ δ α' α W l i z) y :=
    (conditioned_charge_sum i Q y z C₀ δ α' α W).symm
  have ev : N v = ∑ l : Fin r, barP i Q (penaltyKernel C₀ δ α' α W l i z) v :=
    (conditioned_charge_sum i Q v z C₀ δ α' α W).symm
  rw [ey, ev, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold C
  simp_rw [sum_mul]
  exact sum_le_sum fun l _ => hB l ha ha' hκ hκ' hQ hq k z y v

end
end Nonlinear
