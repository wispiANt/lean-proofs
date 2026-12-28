module

public import FixedProof.GaussianReadout

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Nonlinear
noncomputable section

variable {r : ℕ}

theorem gaussian_integrable_exp_abs (m : ℝ) (v : ℝ≥0) (B : ℝ) :
    Integrable (fun x => Real.exp (B * |x|)) (gaussianReal m v) := by
  have ip := integrable_exp_mul_gaussianReal (μ := m) (v := v) B
  have ineg := integrable_exp_mul_gaussianReal (μ := m) (v := v) (-B)
  apply (ip.add ineg).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem integrable_exp_fill {i l : Fin r} (Q y B : ℝ) :
    Integrable (fun g => Real.exp (B * |fill i Q y g l|)) (standardLaw r) := by
  by_cases hl : l = i
  · subst l
    simp only [fill_self]
    exact integrable_const _
  · have law := filled_coordinate_law hl Q y
    change HasLaw _ _ (standardLaw r) at law
    let f := fun x : ℝ => Real.exp (B * |x|)
    have hfm : AEStronglyMeasurable f (Measure.map (fun g => fill i Q y g l) (standardLaw r)) :=
      (show Continuous f by unfold f; fun_prop).aestronglyMeasurable
    apply (integrable_map_measure hfm law.aemeasurable).mp
    rw [law.map_eq]
    exact gaussian_integrable_exp_abs _ _ _

theorem crossMean_bound (hr : 2 ≤ r) {δ α' α C₀ C₁ : ℝ}
    (hδ : 0 < δ) (hα' : 0 ≤ α') (hgap : α' < α) (hα : α < 1)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ qmax > 0, ∀ {a κ Q Q₀ : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 4)
      (hQ : 0 ≤ Q) (hQ0 : 0 < Q₀) (hq : Q ≤ Q₀) (hqmax : Q₀ ≤ qmax)
      (hsmall : 4 * a * Q ≤ 1 / 2) (i j : Fin r) (y z : ℝ),
      crossMean C₀ δ α' α i Q (matchedWeight j a κ Q) y z ≤
        (4 * ((r : ℝ) - 1) ^ 2 * Real.exp (3 * C₀)) *
          Real.exp (-((1 - α / ((r : ℝ) - 1)) ^ 2 * δ ^ 2) / (4 * Q₀)) *
          ((z - y) ^ 2 * scalarWeight r a y * Real.exp (-C₁ * |y|)) := by
  let b := (r : ℝ) - 1
  let c := 1 - α / b
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have b1 : 1 ≤ b := by dsimp [b]; linarith
  have b0 : 0 < b := by linarith
  have α0 : 0 ≤ α := hα'.trans hgap.le
  have hc : 0 < c := sub_pos.mpr ((div_lt_one b0).mpr (hα.trans_le b1))
  obtain ⟨qmax, qm0, tail⟩ := gaussian_cross_tail hc hδ (by positivity : 0 ≤ 3 * C₀)
    hC₁ (by positivity : 0 ≤ 1 / b)
  refine ⟨qmax, qm0, ?_⟩
  intro a κ Q Q₀ ha hκ hκ' hQ hQ0 hq hqmax hsmall i j y z
  let W := matchedWeight j a κ Q
  let e := z - y
  let G := scalarWeight r a y
  let B := 3 * C₀
  let D := 2 * G * Real.exp B * b * e ^ 2
  let μ := standardLaw r
  let v := Real.toNNReal ((Real.sqrt (Q / r)) ^ 2 * (1 - 1 / b))
  let m := -y / b
  let U := {s : ℝ | c * max δ |y| ≤ |s - m|}
  let f := fun l => fun g => rowWeight δ α' α W l (fill i Q y g) *
    penalty C₀ (fill i Q y g l) (-b * e) / b
  have D0 : 0 ≤ D := by dsimp [D, G, scalarWeight]; positivity
  have um : MeasurableSet U := measurableSet_le measurable_const (by fun_prop)
  have hf0 (l : Fin r) (g : Fin r → ℝ) : 0 ≤ f l g := by
    unfold f rowWeight
    exact div_nonneg (mul_nonneg (mul_nonneg (matchedWeight_nonneg hr j ha hκ' hQ hsmall _)
      (mask_nonneg δ α' α l _)) (penalty_nonneg hC₀ _ _)) b0.le
  have rowbound (l : Fin r) (hl : l ∈ univ.erase i) :
      (∫ g, f l g ∂μ) ≤ D *
        (2 * Real.exp (-(c ^ 2 * δ ^ 2) / (4 * Q₀)) * Real.exp (-C₁ * |y|)) := by
    have hli := ne_of_mem_erase hl
    let X := fun g => fill i Q y g l
    let F := fun s : ℝ => Real.exp (B * |s|)
    have law : HasLaw X (gaussianReal m v) μ := filled_coordinate_law hli Q y
    have sBound (g : Fin r → ℝ) : f l g ≤ D * U.indicator F (X g) := by
      by_cases hm : mask δ α' α l (fill i Q y g) = 0
      · simp only [f, rowWeight, hm, mul_zero, zero_mul, zero_div]
        exact mul_nonneg D0 (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
      have hmask := mask_support hδ hα' hgap hm
      have hs : |y| ≤ α * |X g| := by
        have hs := hmask.2 i hli.symm
        rw [fill_self] at hs
        exact hs.le
      have sge : max δ |y| ≤ |X g| := max_le hmask.1.le
        (hs.trans (mul_le_of_le_one_left (abs_nonneg _) hα.le))
      have disp : X g ∈ U := by
        exact (mul_le_mul_of_nonneg_left sge hc.le).trans
          (by simpa only [c, m, neg_div, sub_neg_eq_add] using Curved.cross_cone_separation b0 hs)
      rw [indicator_of_mem disp]
      have wk := matchedWeight_cap hr i j ha hκ hQ hsmall y g
      have rowCap : rowWeight δ α' α W l (fill i Q y g) ≤ 2 * G :=
        (mul_le_of_le_one_right (matchedWeight_nonneg hr j ha hκ' hQ hsmall _)
          (mask_le_one δ α' α l _)).trans wk
      have χcap := penalty_quadratic hC₀ (X g) (-b * e)
      have χ0 := penalty_nonneg hC₀ (X g) (-b * e)
      calc
        _ ≤ (2 * G) * ((Real.exp B * F (X g)) * (-b * e) ^ 2) / b := by
          exact div_le_div_of_nonneg_right (mul_le_mul rowCap χcap χ0 (by
            unfold G scalarWeight; positivity)) b0.le
        _ = _ := by unfold D; field_simp
    have fit : Integrable (fun g => U.indicator F (X g)) μ := by
      have meas : AEStronglyMeasurable (U.indicator F) (Measure.map X μ) :=
        ((show Continuous F by unfold F; fun_prop).measurable.indicator um).aestronglyMeasurable
      apply (integrable_map_measure meas law.aemeasurable).mp
      rw [law.map_eq]
      exact (gaussian_integrable_exp_abs m v B).indicator um
    have integ := integral_mono_of_nonneg (Filter.Eventually.of_forall (hf0 l))
      (fit.const_mul D) (Filter.Eventually.of_forall sBound)
    rw [integral_const_mul, ← integral_map law.aemeasurable
      (((show Continuous F by unfold F; fun_prop).measurable.indicator um).aestronglyMeasurable),
      law.map_eq, integral_indicator um] at integ
    have vv : (v : ℝ) ≤ Q₀ := (fill_variance hr hQ).trans hq
    have mb : |m| ≤ (1 / b) * |y| := by
      rw [show m = -y / b by rfl, abs_div, abs_neg, abs_of_pos b0, div_eq_mul_inv, one_div, mul_comm]
    exact integ.trans (mul_le_mul_of_nonneg_left (tail hQ0 hqmax vv mb) D0)
  unfold crossMean
  have eq (l : Fin r) :
      barP i Q (fun x => rowWeight δ α' α W l x *
        penalty C₀ (x l) (-((r : ℝ) - 1) * (z - x i)) / ((r : ℝ) - 1)) y =
      ∫ g, f l g ∂μ := by simp [barP, f, b, μ, standardLaw, e, fill_self]
  calc
    _ = ∑ l ∈ univ.erase i, ∫ g, f l g ∂μ := sum_congr rfl fun l _ => eq l
    _ ≤ ∑ l ∈ univ.erase i, D *
        (2 * Real.exp (-(c ^ 2 * δ ^ 2) / (4 * Q₀)) * Real.exp (-C₁ * |y|)) :=
      sum_le_sum rowbound
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_erase']; unfold D G B e c b; ring

end
end Nonlinear
