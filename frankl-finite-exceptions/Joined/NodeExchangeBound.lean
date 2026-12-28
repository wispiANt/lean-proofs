module

public import Joined.NodeShift

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_exchange_bound {n : ℕ} (I X Y : Row n) (c : Fin n → ℝ) (K b : ℕ)
    (h₀ C : ℝ) (hc : ∀ x, |c x| ≤ C)
    (he : X.card = Y.card) (hi : (X ∩ I).card = (Y ∩ I).card) :
    |nodeResidual I c K b h₀ X - nodeResidual I c K b h₀ Y| ≤ 2*C*(X \ Y).card := by
  have hsum (U : Row n) : |∑ x ∈ U, c x| ≤ U.card*C :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hc x).trans_eq (by simp))
  have ht : (X \ Y).card = (Y \ X).card := by rw [card_sdiff,card_sdiff,he,inter_comm]
  have hx := sum_sdiff (f := c) (inter_subset_left (s₁ := X) (s₂ := Y))
  have hy := sum_sdiff (f := c) (inter_subset_right (s₁ := X) (s₂ := Y))
  rw [show X \ (X ∩ Y) = X \ Y by ext; simp] at hx
  rw [show Y \ (X ∩ Y) = Y \ X by ext; simp] at hy
  rw [nodeResidual,nodeResidual,hi,← hx,← hy,add_sub_add_right_eq_sub,
    sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
  have h := (abs_sub _ _).trans (add_le_add (hsum (X \ Y)) (hsum (Y \ X)))
  rw [← ht] at h
  exact h.trans_eq (by ring)

end Window.Pairs
