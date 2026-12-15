module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CubicBudget

theorem envelope {x y : ℝ} (hy : y^2 = 1 - x^2) :
    2.22*x + y ≤ 1.6*(1+x^2) := by
  nlinarith [sq_nonneg (y - 1), sq_nonneg (x - 37/70)]

theorem jump {a b x y : ℝ} (hb : 0 < b) :
    2*a*x*(y-x) + a*(1-a/b)*x^2 ≤ b*y^2-a*x^2 := by
  apply le_of_mul_le_mul_left _ hb
  rw [show b*(2*a*x*(y-x) + a*(1-a/b)*x^2) =
    2*b*a*x*(y-x) + a*(b-a)*x^2 by field_simp]
  nlinarith [sq_nonneg (b*y-a*x)]

theorem pairEnergy {h c t g u : ℝ}
    (cases : (h = 47/100 ∧ t = 16/5 ∧ c = 2*h+h*(1-h/(7/10))) ∨
      (h = 7/10 ∧ t = 6 ∧ c = 2*h+(737/500)*h*(1-h/(47/100)))) :
    (197/53)*((1+2*h)*g*u-c*g^2) ≤ t*u^2 := by
  have hs := sq_nonneg (t*u - (197/106)*(1+2*h)*g)
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num at hs ⊢ <;>
    nlinarith [sq_nonneg g]

theorem smallWitness {x v : ℝ} (hx : 3.2 ≤ x) (hx' : x ≤ 3.3)
    (hv : v ≤ 0.225) :
    1/2 ≤ (x-1.6)*(0.313 - 0.4*(x-3.2)*v) := by
  have he : 0 ≤ (x-1.6)*(x-3.2)*(0.225-v) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]

end CubicBudget
#print axioms CubicBudget.envelope
#print axioms CubicBudget.pairEnergy
#print axioms CubicBudget.smallWitness

#print axioms CubicBudget.jump
