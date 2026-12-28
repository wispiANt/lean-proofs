module

public import Joined.TrialFourierExpectation
public import Joined.TrialOverlapComplex

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Window.Pairs

section
attribute [local instance 1001] NormedField.toNormedCommRing
set_option maxHeartbeats 1000000

/-- The unshifted term in the one-step lemma for the actual two-part
overlap and disjoint laws. Each Fourier mode has one bounded phase
factor per row, so the same squared test norms are used throughout. -/
theorem trial_unshifted_fourier_overlap {α β Λ : Type*} [DecidableEq α] [DecidableEq β]
    [MeasurableSpace Λ] (I : Finset α) (J : Finset β) (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ) + b ≤ (4 / 5 : ℝ) * I.card)
    (hab : (a : ℝ) ≤ 6 * b) (hba : (b : ℝ) ≤ 6 * a)
    (hc : 0 < c) (hd : 0 < d) (hJ : c + d ≤ J.card)
    (f g : Finset α → Finset β → ℂ) (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hf : (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, ‖f X U‖ ^ 2) ≤ R)
    (hg : (𝔼 Y ∈ powersetCard b I, 𝔼 V ∈ powersetCard d J, ‖g Y V‖ ^ 2) ≤ S)
    (μ : Measure Λ) (ρ : Λ → ℂ) (hρ : Integrable ρ μ)
    (P Q : Finset α → Finset β → Λ → ℂ)
    (hP : ∀ X U, AEStronglyMeasurable (P X U) μ)
    (hQ : ∀ Y V, AEStronglyMeasurable (Q Y V) μ)
    (hPn : ∀ X U ξ, ‖P X U ξ‖ ≤ 1) (hQn : ∀ Y V ξ, ‖Q Y V ξ‖ ≤ 1) :
    let one₁ (X : Finset α) := (powersetCard b I).filter (fun Y => (X ∩ Y).card = 1)
    let dis₁ (X : Finset α) := powersetCard b (I \ X)
    let dis₂ (U : Finset β) := powersetCard d (J \ U)
    let F (X Y : Finset α) (U V : Finset β) := ∫ ξ, ρ ξ * (P X U ξ * Q Y V ξ) ∂μ
    ‖(𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, f X U * g Y V * F X Y U V) -
      (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, f X U * g Y V * F X Y U V)‖ ≤
      4 * (200 / ((a : ℝ) + b) * Real.sqrt R * Real.sqrt S) * (∫ ξ, ‖ρ ξ‖ ∂μ) := by
  intro one₁ dis₁ dis₂ F
  let A := powersetCard a I ×ˢ powersetCard c J
  let T (w : Finset α × Finset β) := one₁ w.1 ×ˢ dis₂ w.2
  let U (w : Finset α × Finset β) := dis₁ w.1 ×ˢ dis₂ w.2
  let phase (w z : Finset α × Finset β) (ξ : Λ) := P w.1 w.2 ξ * Q z.1 z.2 ξ
  let wgt (w z : Finset α × Finset β) := f w.1 w.2 * g z.1 z.2
  let F' (w z : Finset α × Finset β) := F w.1 z.1 w.2 z.2
  have hp w z : AEStronglyMeasurable (phase w z) μ := (hP w.1 w.2).mul (hQ z.1 z.2)
  have hn (w z : Finset α × Finset β) (ξ : Λ) : ‖phase w z ξ‖ ≤ 1 := by
    rw [show phase w z ξ = P w.1 w.2 ξ * Q z.1 z.2 ξ by rfl, norm_mul]
    simpa only [one_mul] using mul_le_mul (hPn w.1 w.2 ξ) (hQn z.1 z.2 ξ) (norm_nonneg _) zero_le_one
  have hrep (w z : Finset α × Finset β) :
      F' w z = ∫ ξ, ρ ξ * phase w z ξ ∂μ := rfl
  have h := trial_fourier_conditional_laws A T U μ wgt F' ρ phase
    (4 * (200 / ((a : ℝ) + b) * Real.sqrt R * Real.sqrt S)) hρ hp hn hrep ?_
  · simpa only [A, T, U, wgt, F', expect_product] using h
  · intro ξ
    let f' (X : Finset α) (U : Finset β) := f X U * P X U ξ
    let g' (Y : Finset α) (V : Finset β) := g Y V * Q Y V ξ
    have hfp : (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, ‖f' X U‖ ^ 2) ≤ R := by
      refine (expect_le_expect fun X _ => expect_le_expect fun W _ => ?_).trans hf
      rw [show f' X W = f X W * P X W ξ by rfl, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hPn X W ξ)) 2
    have hgp : (𝔼 Y ∈ powersetCard b I, 𝔼 V ∈ powersetCard d J, ‖g' Y V‖ ^ 2) ≤ S := by
      refine (expect_le_expect fun Y _ => expect_le_expect fun V _ => ?_).trans hg
      rw [show g' Y V = g Y V * Q Y V ξ by rfl, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hQn Y V ξ)) 2
    have hbnd := trial_two_part_overlap_complex_product I J a b c d
      ha hb hsize hab hba hc hd hJ f' g' R S hR hS hfp hgp
    have hpoint (X Y : Finset α) (W V : Finset β) :
        f X W * g Y V * (P X W ξ * Q Y V ξ) = f' X W * g' Y V := by
      dsimp only [f', g']
      ring
    simpa only [A, T, U, wgt, phase, expect_product, hpoint, one₁, dis₁, dis₂] using hbnd

end
end Window.Pairs
