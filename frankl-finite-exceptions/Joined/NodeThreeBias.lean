module

public import Joined.NodeBiasFloor

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_three_bias {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ)
    (hm : ∀ x, 0 ≤ mass x) (A B C : Ω → ℝ) (D : ℝ)
    (ha : ∑ x, mass x * Real.exp (6*A x) ≤ D)
    (hb : ∑ x, mass x * Real.exp (6*B x) ≤ D)
    (hc : ∑ x, mass x * Real.exp (6*C x) ≤ D) :
    ∃ e : Ω → ℝ, (∀ x, A x ≤ e x ∧ B x ≤ e x ∧ C x ≤ e x) ∧
      (∑ x, mass x * Real.exp (6*e x)) ≤ 3*D := by
  let e x := max (max (A x) (B x)) (C x)
  refine ⟨e,fun x => ⟨le_max_of_le_left (le_max_left _ _),
    le_max_of_le_left (le_max_right _ _),le_max_right _ _⟩,?_⟩
  have h (x y : ℝ) : Real.exp (6*max x y) ≤ Real.exp (6*x)+Real.exp (6*y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hh := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left ((h (max (A x) (B x)) (C x)).trans
      (add_le_add (h (A x) (B x)) le_rfl)) (hm x)
  simp only [mul_add,sum_add_distrib] at hh
  exact hh.trans ((add_le_add (add_le_add ha hb) hc).trans (by linarith))

end Window.Pairs
