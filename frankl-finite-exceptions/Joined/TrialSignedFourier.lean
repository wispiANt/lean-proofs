module

public import Joined.TrialFourierTransfer

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Window.Pairs

section
attribute [local instance 1001] NormedField.toNormedCommRing
set_option maxHeartbeats 800000

/-- Signed shared scores can be carried as a real weight on orders.
The two phase factors depend separately on the two rows. -/
theorem trial_signed_fourier_score {Ω X Y Λ : Type*} [MeasurableSpace Λ]
    (S : Finset Ω) (x : Ω → X) (y : Ω → Y) (w : Ω → ℝ)
    (μ : Measure Λ) (ρ : Λ → ℂ) (hρ : Integrable ρ μ)
    (P : X → Λ → ℂ) (Q : Y → Λ → ℂ)
    (hP : ∀ a, AEStronglyMeasurable (P a) μ) (hQ : ∀ b, AEStronglyMeasurable (Q b) μ)
    (hp : ∀ a ξ, ‖P a ξ‖ ≤ 1) (hq : ∀ b ξ, ‖Q b ξ‖ ≤ 1)
    (D : ℝ) (hmode : ∀ (u : X → ℝ) (v : Y → ℝ),
      (∀ a, |u a| ≤ 1) → (∀ b, |v b| ≤ 1) →
      |𝔼 j ∈ S, w j * (u (x j) * v (y j))| ≤ D) :
    ‖𝔼 j ∈ S, (w j : ℂ) * (∫ ξ, ρ ξ * (P (x j) ξ * Q (y j) ξ) ∂μ)‖ ≤
      4 * D * (∫ ξ, ‖ρ ξ‖ ∂μ) := by
  let phase (j : Ω) (ξ : Λ) := P (x j) ξ * Q (y j) ξ
  have hn (j : Ω) (ξ : Λ) : ‖phase j ξ‖ ≤ 1 := by
    unfold phase
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hq _ _)).trans (hp _ _)
  have hm (ξ : Λ) : ‖𝔼 j ∈ S, (w j : ℂ) * phase j ξ‖ ≤ 4 * D := by
    let z := 𝔼 j ∈ S, (w j : ℂ) * phase j ξ
    let F (u : X → ℝ) (v : Y → ℝ) := 𝔼 j ∈ S, w j * (u (x j) * v (y j))
    let a := fun t => (P t ξ).re
    let b := fun t => (P t ξ).im
    let c := fun t => (Q t ξ).re
    let d := fun t => (Q t ξ).im
    have ha (t) : |a t| ≤ 1 := (Complex.abs_re_le_norm _).trans (hp t ξ)
    have hb (t) : |b t| ≤ 1 := (Complex.abs_im_le_norm _).trans (hp t ξ)
    have hc (t) : |c t| ≤ 1 := (Complex.abs_re_le_norm _).trans (hq t ξ)
    have hd (t) : |d t| ≤ 1 := (Complex.abs_im_le_norm _).trans (hq t ξ)
    have hr : z.re = F a c - F b d := by
      have h := map_expect (Complex.reLm.restrictScalars ℚ≥0)
        (fun j => (w j : ℂ) * phase j ξ) S
      change z.re = 𝔼 j ∈ S, ((w j : ℂ) * phase j ξ).re at h
      rw [h]
      simp only [F, a, b, c, d, phase, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_sub, expect_sub_distrib]
    have hi : z.im = F a d + F b c := by
      have h := map_expect (Complex.imLm.restrictScalars ℚ≥0)
        (fun j => (w j : ℂ) * phase j ξ) S
      change z.im = 𝔼 j ∈ S, ((w j : ℂ) * phase j ξ).im at h
      rw [h]
      simp only [F, a, b, c, d, phase, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_add, expect_add_distrib]
    have hr' : |z.re| ≤ D + D := hr ▸ (abs_sub _ _).trans
      (add_le_add (hmode a c ha hc) (hmode b d hb hd))
    have hi' : |z.im| ≤ D + D := hi ▸ (abs_add_le _ _).trans
      (add_le_add (hmode a d ha hd) (hmode b c hb hc))
    have hz : ‖z‖ ≤ |z.re| + |z.im| := by
      simpa only [Complex.re_add_im, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs] using norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
    exact hz.trans (by linarith only [hr', hi'])
  let W (j : Ω) := (w j : ℂ) / S.card
  have he (G : Ω → ℂ) :
      (𝔼 j ∈ S, (w j : ℂ) * G j) = ∑ j ∈ S, W j * G j := by
    simp only [W, expect_eq_sum_div_card, sum_div, div_mul_eq_mul_div]
  rw [he]
  refine trial_fourier_integrate_comparison S μ W _ ρ phase _ hρ
    (fun j _ => (hP _).mul (hQ _)) (fun j _ => hn j) (fun j _ => rfl) ?_
  intro ξ
  rw [← he (fun j => phase j ξ)]
  exact hm ξ

end
end Window.Pairs
