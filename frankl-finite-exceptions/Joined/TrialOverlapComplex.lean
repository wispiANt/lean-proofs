module

public import Mathlib.Analysis.Complex.Basic
public import Joined.TrialOverlapOperator

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

private theorem inner_expect_re {Ω : Type*} (S : Finset Ω) (f : Ω → ℂ) :
    (𝔼 x ∈ S, f x).re = 𝔼 x ∈ S, (f x).re :=
  map_expect (Complex.reLm.restrictScalars ℚ≥0) f S

private theorem inner_expect_im {Ω : Type*} (S : Finset Ω) (f : Ω → ℂ) :
    (𝔼 x ∈ S, f x).im = 𝔼 x ∈ S, (f x).im :=
  map_expect (Complex.imLm.restrictScalars ℚ≥0) f S

/-- The two-part overlap correction for a complex product mode, such
as the Fourier phase times the two private continuation tests. -/
theorem trial_two_part_overlap_complex_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ) + b ≤ (4 / 5 : ℝ) * I.card)
    (hab : (a : ℝ) ≤ 6 * b) (hba : (b : ℝ) ≤ 6 * a)
    (hc : 0 < c) (hd : 0 < d) (hJ : c + d ≤ J.card)
    (f g : Finset α → Finset β → ℂ) (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hf : (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, ‖f X U‖ ^ 2) ≤ R)
    (hg : (𝔼 Y ∈ powersetCard b I, 𝔼 V ∈ powersetCard d J, ‖g Y V‖ ^ 2) ≤ S) :
    let one₁ (X : Finset α) := (powersetCard b I).filter (fun Y => (X ∩ Y).card = 1)
    let dis₁ (X : Finset α) := powersetCard b (I \ X)
    let dis₂ (U : Finset β) := powersetCard d (J \ U)
    ‖(𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, f X U * g Y V) -
      (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, f X U * g Y V)‖ ≤
      4 * (200 / ((a : ℝ) + b) * Real.sqrt R * Real.sqrt S) := by
  intro one₁ dis₁ dis₂
  let Δ (u v : Finset α → Finset β → ℝ) :=
    (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, u X U * v Y V) -
    (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, u X U * v Y V)
  let z : ℂ :=
    (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, f X U * g Y V) -
    (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, f X U * g Y V)
  let fr (X : Finset α) (U : Finset β) := (f X U).re
  let fi (X : Finset α) (U : Finset β) := (f X U).im
  let gr (Y : Finset α) (V : Finset β) := (g Y V).re
  let gi (Y : Finset α) (V : Finset β) := (g Y V).im
  let T := 200 / ((a : ℝ) + b) * Real.sqrt R * Real.sqrt S
  have hreal (u v : Finset α → Finset β → ℝ)
      (hu : (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, u X U ^ 2) ≤ R)
      (hv : (𝔼 Y ∈ powersetCard b I, 𝔼 V ∈ powersetCard d J, v Y V ^ 2) ≤ S) :
      |Δ u v| ≤ T := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by dsimp [T]; positivity)
    rw [sq_abs]
    simp only [T, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hS]
    exact (trial_two_part_overlap_product I J a b c d ha hb hsize hab hba hc hd hJ u v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hv
        (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hcoord (A : Finset (Finset α)) (B : Finset (Finset β))
      (F : Finset α → Finset β → ℂ) (G : ℂ → ℝ) (hG : ∀ t, |G t| ≤ ‖t‖) :
      (𝔼 X ∈ A, 𝔼 U ∈ B, G (F X U) ^ 2) ≤ 𝔼 X ∈ A, 𝔼 U ∈ B, ‖F X U‖ ^ 2 := by
    refine expect_le_expect fun X _ => expect_le_expect fun U _ => ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hG (F X U)) 2
  have hfr : (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, fr X U ^ 2) ≤ R :=
    (hcoord _ _ f Complex.re Complex.abs_re_le_norm).trans hf
  have hfi : (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, fi X U ^ 2) ≤ R :=
    (hcoord _ _ f Complex.im Complex.abs_im_le_norm).trans hf
  have hgr : (𝔼 Y ∈ powersetCard b I, 𝔼 V ∈ powersetCard d J, gr Y V ^ 2) ≤ S :=
    (hcoord _ _ g Complex.re Complex.abs_re_le_norm).trans hg
  have hgi : (𝔼 Y ∈ powersetCard b I, 𝔼 V ∈ powersetCard d J, gi Y V ^ 2) ≤ S :=
    (hcoord _ _ g Complex.im Complex.abs_im_le_norm).trans hg
  have hre : z.re = Δ fr gr - Δ fi gi := by
    simp only [z, Δ, fr, fi, gr, gi, Complex.sub_re, inner_expect_re, Complex.mul_re, expect_sub_distrib]
    ring
  have him : z.im = Δ fr gi + Δ fi gr := by
    simp only [z, Δ, fr, fi, gr, gi, Complex.sub_im, inner_expect_im, Complex.mul_im, expect_add_distrib]
    ring
  have Hre : |z.re| ≤ T + T := by
    rw [hre]
    exact (abs_sub _ _).trans (add_le_add (hreal fr gr hfr hgr) (hreal fi gi hfi hgi))
  have Him : |z.im| ≤ T + T := by
    rw [him]
    exact (abs_add_le _ _).trans (add_le_add (hreal fr gi hfr hgi) (hreal fi gr hfi hgr))
  change ‖z‖ ≤ 4 * T
  calc
    _ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ :=
      congrArg (fun x : ℂ => ‖x‖) (Complex.re_add_im z).symm
    _ ≤ |z.re| + |z.im| := by
      simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] using
        norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
    _ ≤ _ := by linarith only [Hre, Him]

end Window.Pairs
