module

public import Joined.Tree.CurvatureGaussianGrowth
public import Joined.Tree.CurvatureProductBudget

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

/-- Replacing Gaussian parameters for scores with uniformly bounded
fourth moments. The derivative may grow linearly in the score. -/
theorem curvature_growth_reference_l2 {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty)
    (f f₁ f₂ f₃ : ℝ → ℝ) (A D : ℝ) (hA : 0 < A) (hD : 0 ≤ D)
    (hf : ∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x)
    (hb : ∀ x, |f₁ x| ≤ A*(1+|x|) ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A)
    (hg : ∀ x, |f x| ≤ D*(1+|x|)^2)
    (F μ ν w : Ω → ℝ) (ρ σ τ : ℝ) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hσ' : σ ≤ 4)
    (hw : ∀ x ∈ S, |μ x| ≤ w x ∧ |ν x| ≤ w x ∧ |μ x-ν x| ≤ ρ*w x) :
    let G (x : Ω) := gaussianMean σ (fun z => f (μ x+z))
    let H (x : Ω) := gaussianMean τ (fun z => f (ν x+z))
    (𝔼 x ∈ S, (F x-H x)^2) ≤
      2*(𝔼 x ∈ S, (F x-G x)^2) + 648*A^2*ρ^2*(𝔼 x ∈ S, (w x)^2) +
        32*A^2*ρ^2*(𝔼 x ∈ S, (w x)^4) + A^2*(σ^2-τ^2)^2 := by
  intro G H
  have hpt (x : Ω) (hx : x ∈ S) :
      (F x-H x)^2 ≤ 2*(F x-G x)^2 + 648*A^2*ρ^2*(w x)^2 +
        32*A^2*ρ^2*(w x)^4 + A^2*(σ^2-τ^2)^2 := by
    obtain ⟨hμ,hν,hΔ⟩ := hw x hx
    have hw₀ : 0 ≤ w x := (abs_nonneg _).trans hμ
    have h := curvature_gaussian_growth_parameters f f₁ f₂ f₃ A D hA hD hf hb hg (μ x) (ν x) σ τ hσ hτ
    change |G x-H x| ≤ _ at h
    have hm : A* |μ x-ν x| *(1+|μ x|+|ν x|+2* |σ|) ≤ A*ρ*w x*(9+2*w x) := by
      rw [abs_of_nonneg hσ]
      have hW : 1+|μ x|+|ν x|+2*σ ≤ 9+2*w x := by linarith only [hμ,hν,hσ']
      calc
        _ ≤ (A*(ρ*w x))*(9+2*w x) := mul_le_mul
          (mul_le_mul_of_nonneg_left hΔ hA.le) hW (by positivity) (by positivity)
        _ = _ := by ring
    let B := A*ρ*w x*(9+2*w x)
    let V := A*(|σ^2-τ^2|/2)
    have hs := pow_le_pow_left₀ (abs_nonneg _) (h.trans (add_le_add hm le_rfl)) 2
    rw [sq_abs] at hs
    have he : (F x-H x)^2 ≤ 2*(F x-G x)^2+2*(G x-H x)^2 := by
      nlinarith only [sq_nonneg (F x-G x-(G x-H x))]
    have hERR : (G x-H x)^2 ≤ 2*B^2+2*V^2 := by
      exact hs.trans (by change (B+V)^2 ≤ _; nlinarith only [sq_nonneg (B-V)])
    have hB : B^2 ≤ A^2*ρ^2*(162*(w x)^2+8*(w x)^4) := by
      dsimp only [B]
      have hsW : (9+2*w x)^2 ≤ 162+8*(w x)^2 := by
        nlinarith only [sq_nonneg (9-2*w x)]
      calc
        _ = (A*ρ*w x)^2*(9+2*w x)^2 := by ring
        _ ≤ (A*ρ*w x)^2*(162+8*(w x)^2) :=
          mul_le_mul_of_nonneg_left hsW (sq_nonneg _)
        _ = _ := by ring
    have hV : 4*V^2 = A^2*(σ^2-τ^2)^2 := by dsimp only [V]; rw [mul_pow,div_pow,sq_abs]; ring
    linarith only [he,hERR,hB,hV,
      show 4*(A^2*ρ^2*(162*(w x)^2+8*(w x)^4)) =
        648*A^2*ρ^2*(w x)^2+32*A^2*ρ^2*(w x)^4 by ring]
  exact (expect_le_expect hpt).trans_eq (by simp only [expect_add_distrib,← mul_expect,expect_const hS])

end WindowTree
