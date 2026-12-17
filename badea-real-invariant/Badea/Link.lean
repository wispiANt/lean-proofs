module

public import Badea.Blocks

@[expose] public section
open IspMinimal Polynomial
open scoped InnerProductSpace
namespace Badea

/-- One step exposes only real estimates to the infinite construction. -/
structure Link (b c : Block) (M δ : ℝ) (F : Finset ℂ[X]) where
  s : EndSplit (space b) (space c)
  μ : ℝ
  positive : 0 < μ
  grows : b.q < c.q
  compat : ∀ x, rotation c (s.incl x) = s.incl (rotation b x)
  stretch : ∃ x : space c, x ≠ 0 ∧ M * ‖x‖ ≤ ‖rotation c x‖
  step : ∀ p ∈ F, ‖op c p‖ ≤ ‖op b p‖ + δ ∧
    ∀ x, ‖op c p (s.incl x) - s.incl (op b p x)‖ ≤ δ * ‖x‖
  place : s.Places (tests b) (tests c) δ
  reach : ∀ a z : space b, 7/8 ≤ ‖a‖ → ‖a‖ ≤ 1 → 7/8 ≤ ‖z‖ → ‖z‖ ≤ 1 →
    ∀ v w : space c, ‖v - s.incl a‖ ≤ 1/4 → ‖w - s.incl z‖ ≤ 1/4 →
       ∃ D ∈ tests c, μ ≤ ⟪D v,w⟫_ℝ
  a : ℝ
  bound : ‖a • gen c ^ (2*b.q)‖ ≤ ‖imag b‖ + δ
  approx : ∀ x, ‖(a • gen c ^ (2*b.q)) (s.incl x) -
    s.incl ((imag b * gen b) x)‖ ≤ δ * ‖x‖

def canStep : Prop :=
  ∀ (b : Block) (M δ : ℝ) (F : Finset ℂ[X]), 0 < δ →
    Nonempty (Σ c, Link b c M δ F)

end Badea
