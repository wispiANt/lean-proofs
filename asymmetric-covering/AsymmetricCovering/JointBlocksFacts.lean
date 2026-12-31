module
public import AsymmetricCovering.JointBlocksInput

/-! The table expectation hypothesis in FrozenBound supplies the pushforward
identity required by the simultaneous matching estimate. -/
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Cells
open scoped Classical
noncomputable section

variable {F I K U Z : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype Fˣ] [Fintype I] [Fintype Iˣ] [Fintype K] [Fintype U] [Nonempty U] [Fintype Z]
  {W W₀ : Finset K} {s₀ s₁ : ℕ} {p ρ β ξ C : ℝ}

theorem Uniform.of_test (h : Uniform F I K W W₀ s₀ s₁ p β ρ ξ C) (T : Tower F I K)
    (m : Z → ℝ) (B : Z → Exclusions F I K U) (t : I × K → Set (Fˣ × U) → ℝ)
    (hn : ∀ z, 0 ≤ m z) (hs : ∑ z, m z = 1)
    (ht : ∀ b s, 0 ≤ t b s) (ht' : ∀ b, ∑ s, t b s = 1)
    (hb : ∀ b a, (∑ s, if a ∈ s then t b s else 0) = β)
    (he : ∀ Y : Exclusions F I K U → ℝ, ∑ z, m z * Y (B z) = ∑ E, mass t E * Y E) :
    Facts T W W₀ s₀ s₁ p ρ ξ C m B := by
  refine h U Z T m hn hs B t ht' ht hb ?_
  intro b
  have hh := he (fun E => if E = b then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at hh
  refine Eq.trans ?_ hh
  exact sum_congr rfl fun _ _ => by congr 1

end
end AsymmetricCovering.Stream
