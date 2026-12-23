module

public import RainbowP5.Optimizers

@[expose] public section
namespace RainbowP5.Measure
open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Normalized Figure 9 witness with masses 1, 1, 1 and r. -/
def witness (r : R) (hp : 0 ≤ r) : Measure R where
  I f := f 2 + f 7 + f 23 + r * f 52
  add := by intros; grind -ext
  mul := by intros; grind -ext
  mono := by
    intro f g h
    have := h 2
    have := h 7
    have := h 23
    have := mul_le_mul_of_nonneg_left (h 52) hp
    grind -ext
  swap := by intro f; grind -ext

theorem witnessOptimal (r : R) (hp : 0 ≤ r) :
    (witness r hp).total = 3+r ∧ (witness r hp).optimal r := by
  have masks :
      (S 2 = 0 ∧ S 7 = 0 ∧ S 23 = 0 ∧ S 52 = 0) ∧
      (A 2 = 1 ∧ A 7 = 1 ∧ A 23 = 1 ∧ A 52 = 0) ∧
      (a 1 2 = 1 ∧ a 1 7 = 0 ∧ a 1 23 = 0 ∧ a 1 52 = 0) ∧
      (a 2 2 = 0 ∧ a 2 7 = 1 ∧ a 2 23 = 0 ∧ a 2 52 = 0) ∧
      (a 3 2 = 0 ∧ a 3 7 = 0 ∧ a 3 23 = 1 ∧ a 3 52 = 0) ∧
      (B 2 = 0 ∧ B 7 = 0 ∧ B 23 = 0 ∧ B 52 = 1) := by decide +kernel
  simp only [total,witness,optimal,mass,masks,Semiring.natCast_zero,Semiring.natCast_one]
  grind -ext

theorem attained (r : R) (hp : 0 ≤ r) (hr : r^2 = 8) :
    ∃ μ : Measure R, μ.total = 3+r ∧ ∀ c, 9 ≤ μ.form c :=
  ⟨witness r hp, (witnessOptimal r hp).1, optimal_forms _ hr (witnessOptimal r hp).2⟩

end RainbowP5.Measure
