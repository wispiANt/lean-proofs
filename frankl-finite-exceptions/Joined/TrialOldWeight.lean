module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs

theorem trial_private_old_weight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Finset α) (U : Finset β)
    (f : Finset α → Finset β → ℝ) (c : α → ℝ) (d : β → ℝ)
    (s g : ℝ) (u b : ℝ × ℝ) (W : ℝ × ℝ → ℝ) :
    let score (A : Finset α) (B : Finset β) :=
      ((∑ x ∈ A, c x) + ∑ y ∈ B, d y) / s
    (𝔼 x ∈ univ \ X, 𝔼 y ∈ U, f (insert x X) (U.erase y) * g *
      W (score (insert x X) (U.erase y) • u + b + ((d y - c x)/s) • u)) =
      (𝔼 x ∈ univ \ X, 𝔼 y ∈ U, f (insert x X) (U.erase y)) * g *
        W (score X U • u + b) := by
  intro score
  simp only [expect_mul]
  refine expect_congr rfl fun x hx => expect_congr rfl fun y hy => ?_
  have he : score (insert x X) (U.erase y) + (d y - c x)/s = score X U := by
    unfold score
    rw [sum_insert (mem_sdiff.mp hx).2, sum_erase_eq_sub hy]
    ring
  rw [add_right_comm (_ • u) b, ← add_smul, he]

end Window.Pairs
