module

public import Joined.Tree.CurvatureFourier

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators FourierTransform

namespace WindowTree

/-- A bounded real product comparison between two finite laws
transfers to a smooth test of the sum of the two scores. -/
theorem curvature_fourier_law_difference {Ω Θ : Type*}
    (S : Finset Ω) (T : Finset Θ) (μ : Ω → ℝ) (ν : Θ → ℝ)
    (X Y : Ω → ℝ) (U V : Θ → ℝ)
    (h : ℝ → ℂ) (ε : ℝ) (hh : ContDiff ℝ 2 h) (hs : HasCompactSupport h)
    (hprod : ∀ f g : ℝ → ℝ, (∀ z, |f z| ≤ 1) → (∀ z, |g z| ≤ 1) →
      |(∑ x ∈ S, μ x*f (X x)*g (Y x))-(∑ y ∈ T, ν y*f (U y)*g (V y))| ≤ ε) :
    ‖(∑ x ∈ S, (μ x : ℂ)*h (X x+Y x))-(∑ y ∈ T, (ν y : ℂ)*h (U y+V y))‖ ≤
      (4*ε)*(∫ t, ‖𝓕 h t‖) := by
  let W : Ω ⊕ Θ → ℝ := Sum.elim μ (fun y => -ν y)
  let A : Ω ⊕ Θ → ℝ := Sum.elim X U
  let B : Ω ⊕ Θ → ℝ := Sum.elim Y V
  have hP (f g : ℝ → ℝ) (hf : ∀ z, |f z| ≤ 1) (hg : ∀ z, |g z| ≤ 1) :
      |∑ p ∈ S.disjSum T, W p*f (A p)*g (B p)| ≤ ε := by
    rw [sum_disjSum]
    simp only [W,A,B,Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,← sub_eq_add_neg]
    exact hprod f g hf hg
  have H := curvature_fourier_real_products (S.disjSum T) W A B h ε hh hs hP
  rw [sum_disjSum] at H
  simpa only [W,A,B,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_neg,neg_mul,sum_neg_distrib,
    ← sub_eq_add_neg] using H

end WindowTree
