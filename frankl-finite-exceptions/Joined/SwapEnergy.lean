module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- The exchange difference for one involution. -/
def exchangeDiff {Ω : Type*} (σ : Ω ≃ Ω) (g : Ω → ℝ) (x : Ω) : ℝ :=
  g (σ x) - g x

/-- Moving an involution to the other factor of the uniform sum gives
the integration-by-parts identity for the exchange energy in §24.4. -/
theorem exchange_energy_integration {Ω : Type*} [Fintype Ω]
    (σ : Ω ≃ Ω) (hs : Function.Involutive σ) (g Γ : Ω → ℝ) :
    (∑ x, Γ x * exchangeDiff σ g x ^ 2) =
      -(2 * ∑ x, g x * Γ x * exchangeDiff σ g x) -
        ∑ x, g x * exchangeDiff σ g x * exchangeDiff σ Γ x := by
  let e (x : Ω) := Γ x * exchangeDiff σ g x ^ 2 +
    2 * (g x * Γ x * exchangeDiff σ g x) + g x * exchangeDiff σ g x * exchangeDiff σ Γ x
  have hsum : (∑ x, e (σ x)) = ∑ x, e x := Equiv.sum_comp σ e
  have hpoint (x : Ω) : e (σ x) + e x = 0 := by
    unfold e exchangeDiff
    rw [hs x]
    ring
  have hz : (∑ x, e x) + ∑ x, e x = 0 := by
    calc
      _ = (∑ x, e (σ x)) + ∑ x, e x := congrArg (fun t => t + ∑ x, e x) hsum.symm
      _ = ∑ x, (e (σ x) + e x) := sum_add_distrib.symm
      _ = 0 := sum_eq_zero fun x _ => hpoint x
  have he : (∑ x, e x) =
      (∑ x, Γ x * exchangeDiff σ g x ^ 2) +
        2 * (∑ x, g x * Γ x * exchangeDiff σ g x) +
          ∑ x, g x * exchangeDiff σ g x * exchangeDiff σ Γ x := by
    simp_rw [e, sum_add_distrib, ← mul_sum]
  linarith only [he, hz]

/-- Squared exchange differences are invariant when the exchange is
also applied to the observation. -/
theorem exchange_move_square {Ω : Type*} [Fintype Ω]
    (σ : Ω ≃ Ω) (hs : Function.Involutive σ) (g F : Ω → ℝ) :
    (∑ x, exchangeDiff σ g x ^ 2 * F (σ x)) =
      ∑ x, exchangeDiff σ g x ^ 2 * F x := by
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun x => exchangeDiff σ g x ^ 2 * F x))
  apply sum_congr rfl
  intro x _
  unfold exchangeDiff
  rw [hs x]
  ring

/-- The difference of two exchange energies can be written with one
mixed difference after conjugation has aligned the two exchanges. -/
theorem exchange_mixed_difference {Ω : Type*} (σ ρ ρ' : Ω ≃ Ω)
    (h : ∀ x, ρ' (σ x) = σ (ρ x)) (g : Ω → ℝ) (x : Ω) :
    exchangeDiff ρ' g (σ x)^2 - exchangeDiff ρ g x^2 =
      (exchangeDiff ρ' g (σ x) + exchangeDiff ρ g x) *
        (exchangeDiff σ g (ρ x) - exchangeDiff σ g x) := by
  unfold exchangeDiff
  rw [h x]
  ring

/-- The second-moment identity for an individual involutive exchange. -/
theorem exchange_square_sum {Ω : Type*} [Fintype Ω]
    (σ : Ω ≃ Ω) (hs : Function.Involutive σ) (g : Ω → ℝ) :
    (∑ x, exchangeDiff σ g x ^ 2) = -(2 * ∑ x, g x * exchangeDiff σ g x) := by
  have h := exchange_energy_integration σ hs g (fun _ => 1)
  simpa only [one_mul, mul_one, exchangeDiff, sub_self, mul_zero, sum_const_zero, sub_zero] using h

end WindowRanks
