module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_design_loss (A L C C₀ C₁ C₂ B R T X Y E : ℝ)
    (ha : 1 ≤ A) (hl : 0 ≤ L) (hc : 0 ≤ C) (hc₀ : 0 ≤ C₀) (hc₁ : 0 ≤ C₁)
    (hc₂ : 0 ≤ C₂) (hb : 0 ≤ B) (hr : 0 ≤ R) (ht : 0 ≤ T)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : 0 ≤ E) :
    let loss (a : ℝ) :=
      2*((6+2*a^2)*R+T) + 128*a*L*(C₂+64*a*C)*X +
        (64*a*C*Y + (C₀+C₁)*(64*a)^2*Y +
          2*B*(64*a)*Y + 2*B*(64*a)^2*E)
    loss A ≤ A^2 * loss 1 := by
  intro loss
  have h : 0 ≤ A^2 - 1 := by nlinarith
  have h' : 0 ≤ A^2 - A := by nlinarith
  apply sub_nonneg.mp
  have eq : A^2 * loss 1 - loss A =
      (A^2-1)*(12*R + 2*T) + (A^2-A)*(128*L*C₂*X + 64*C*Y + 128*B*Y) := by
    unfold loss
    ring
  rw [eq]
  positivity

end Window.Pairs
