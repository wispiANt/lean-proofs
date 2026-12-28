module

public import FixedProof.FinishRounding
public import FixedProof.Signs

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- Separate prescribed-designation estimates on the two sides imply the
wrong-sign bound for the projected vector, with a loss proportional to the
normalized-to-projected error. -/
theorem side_prescription_tail {n m : ℕ} (v v₀ : Fin n → ℝ) {C μ : ℝ} (hμ : 0 < μ)
    (bound : ∀ x, -C ≤ Sc.ysign m v x)
    (pin : ∀ g ⊆ inside n m, μ ≤ (g.card : ℝ) →
      -(1 / 16) * g.card ≤ ∑ x ∈ g, Sc.ysign m v x)
    (pout : ∀ g ⊆ (inside n m)ᶜ, μ ≤ (g.card : ℝ) →
      -(1 / 16) * g.card ≤ ∑ x ∈ g, Sc.ysign m v x) :
    (∑ x ∈ univ.filter (fun x => Sc.ysign m v₀ x < -(1 / 4)), Sc.ysign m v₀ x ^ 2) ≤
      4 * μ * C ^ 2 + 4 * normSq (fun x => v x - v₀ x) := by
  let y := Sc.ysign m v
  let y₀ := Sc.ysign m v₀
  let bad := fun x => y₀ x < -(1 / 4)
  have h₁ := Curved.wrong_sign_tail (inside n m) y y₀ hμ (fun x _ => bound x) pin
  have h₂ := Curved.wrong_sign_tail (inside n m)ᶜ y y₀ hμ (fun x _ => bound x) pout
  have sq (x : Fin n) : (y x - y₀ x) ^ 2 = (v x - v₀ x) ^ 2 := by
    unfold y y₀ Sc.ysign
    split_ifs <;> ring
  simp only [sq] at h₁ h₂
  change (∑ x ∈ univ.filter bad, y₀ x ^ 2) ≤ _
  rw [sum_filter, split_sides (m := m), ← sum_filter, ← sum_filter]
  unfold normSq
  rw [split_sides (m := m)]
  linarith only [h₁, h₂]

end Last
