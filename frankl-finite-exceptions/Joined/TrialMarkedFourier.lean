module

public import Joined.TrialOrderScore
public import Joined.TrialSignedFourier

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Window.Pairs
section
attribute [local instance 1001] NormedField.toNormedCommRing
set_option maxHeartbeats 1000000

private theorem mode_norm {α β : Type*} (A : Finset α) (B : Finset β)
    (f : α → β → ℝ) (u : α × β → ℝ) (hu : ∀ t, |u t| ≤ 1) (i : ℕ) :
    (𝔼 x ∈ A, 𝔼 y ∈ B, (f x y * u (x,y)) ^ (2*i)) ≤
      𝔼 x ∈ A, 𝔼 y ∈ B, f x y ^ (2*i) := by
  refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
  rw [pow_mul, pow_mul, mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (sq_nonneg _)
    (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hu (x,y)) 2)) _

/-- The derivative multiplier at the marked boundary, for either
the line or the plane part of the Fourier representation. -/
theorem trial_marked_fourier_score {α β Λ : Type*} [MeasurableSpace Λ] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint A C) (p : α) (hp : p ∈ A)
    (hroom : A.card - 1 + 2 * (C.card + 1) ≤ Fintype.card α)
    (f g : Finset α → Finset β → ℝ) (c : α → ℝ) (hc : ∑ x : α, c x = 0)
    (L R T U V : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hbound : ∀ x, |c x| ≤ L)
    (hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 2) ≤ R ^ 2)
    (hg : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 2) ≤ T ^ 2)
    (hf4 : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 4) ≤ U ^ 4)
    (hg4 : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 4) ≤ V ^ 4)
    (μ : Measure Λ) (ρ : Λ → ℂ) (hρ : Integrable ρ μ)
    (P Q : Finset α × Finset β → Λ → ℂ)
    (hP : ∀ a, AEStronglyMeasurable (P a) μ) (hQ : ∀ b, AEStronglyMeasurable (Q b) μ)
    (hPn : ∀ a ξ, ‖P a ξ‖ ≤ 1) (hQn : ∀ b ξ, ‖Q b ξ‖ ≤ 1) :
    let n : ℝ := A.card
    let X (π : Equiv.Perm α) (τ : Equiv.Perm β) := (A.map π.toEmbedding, B.map τ.toEmbedding)
    let Y (π : Equiv.Perm α) (τ : Equiv.Perm β) :=
      ((insert p C).map π.toEmbedding, D.map τ.toEmbedding)
    ‖𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      ((f (X π τ).1 (X π τ).2 * c (π p) * g (Y π τ).1 (Y π τ).2 : ℝ) : ℂ) *
        (∫ ξ, ρ ξ * (P (X π τ) ξ * Q (Y π τ) ξ) ∂μ)‖ ≤
      4 * (R * T * (L * (2 / Real.sqrt (↑(C.card+1 : ℕ)))) +
      U * V * Real.sqrt ((n * (Fintype.card α - n) / (Fintype.card α * (Fintype.card α - 1))) *
        (∑ x : α, c x ^ 2) / n^2)) * (∫ ξ, ‖ρ ξ‖ ∂μ) := by
  intro n X Y
  let S := (univ : Finset (Equiv.Perm α)) ×ˢ (univ : Finset (Equiv.Perm β))
  let w (j : Equiv.Perm α × Equiv.Perm β) :=
    f (X j.1 j.2).1 (X j.1 j.2).2 * c (j.1 p) * g (Y j.1 j.2).1 (Y j.1 j.2).2
  rw [← expect_product']
  refine trial_signed_fourier_score S (fun j => X j.1 j.2) (fun j => Y j.1 j.2)
    w μ ρ hρ P Q hP hQ hPn hQn _ ?_
  intro u v hu hv
  have he := trial_marked_order_score A C B D h p hp hroom
    (fun x y => f x y * u (x,y)) (fun x y => g x y * v (x,y))
    c hc L R T U V hL hR hT hU hV hbound
    ((mode_norm _ _ f u hu 1).trans hf) ((mode_norm _ _ g v hv 1).trans hg)
    ((mode_norm _ _ f u hu 2).trans hf4) ((mode_norm _ _ g v hv 2).trans hg4)
  refine le_trans (le_of_eq ?_) he
  congr 1
  unfold S
  rw [expect_product]
  refine expect_congr rfl fun π _ => expect_congr rfl fun τ _ => ?_
  dsimp only [w, X, Y]
  ring

end
end Window.Pairs
