module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
namespace Kurz
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Outside each hyperplane the number of points is divisible by 2^r.
The zero form adds the vacuous test on the empty set. -/
def Divisible (S : Finset V) (r : ℕ) : Prop :=
  ∀ ξ : V →ₗ[ZMod 2] ZMod 2, 2 ^ r ∣ (S.filter fun x => ξ x ≠ 0).card

/-- The nonzero vectors of the members of the family partition S.
Binary points have unique nonzero representatives. -/
def Splits (S : Finset V) (r d : ℕ) : Prop :=
  ∃ C : Finset (Submodule (ZMod 2) V), C.card = d ∧
    (∀ K ∈ C, Module.finrank (ZMod 2) K = r + 1) ∧
    ∀ x : V, x ≠ 0 → (C.filter fun K => x ∈ K).card = if x ∈ S then 1 else 0

/-- The same parameters must work simultaneously in all finite ambient spaces. -/
def Universal (r d : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (S : Finset V), 0 ∉ S → S.card = d * (2 ^ (r + 1) - 1) →
    Divisible S r → Splits S r d
end Kurz

open Filter

/-- Kurz, Divisible Codes, v5, Conjecture 11.13, printed page 100.
We extend the multiplier to zero, where no splitting is required. -/
theorem Kurz.conjecture_11_13 :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ r : ℕ, 0 < r → 0 < f r ∧ Kurz.Universal r (f r) := by
  sorry
