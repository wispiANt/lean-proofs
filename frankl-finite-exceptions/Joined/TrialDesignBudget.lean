module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_design_budget {Ω : Type*} (s : Finset Ω) (mass moment : Ω → ℝ)
    (hmass : ∀ x ∈ s, 0 ≤ mass x) (hunit : ∑ x ∈ s, mass x = 1)
    (hm : ∀ x ∈ s, 0 ≤ moment x) (S B : ℝ) (hS : 1 ≤ S)
    (hb : ∑ x ∈ s, mass x * moment x ≤ B*S^16) :
    ∃ A : Ω → ℝ, (∀ x ∈ s, 1 ≤ A x ∧ moment x ≤ A x ^ 4 * S^16) ∧
      ∑ x ∈ s, mass x * A x ^ 2 ≤ 1 + B := by
  have hs : 0 < S := by linarith
  let A := fun x => Real.sqrt (1 + moment x / S^16)
  have e (x) (hx : x ∈ s) : A x ^ 2 = 1 + moment x / S^16 := by
    have := hm x hx
    exact Real.sq_sqrt (by positivity)
  refine ⟨A,?_,?_⟩
  · intro x hx
    have h₀ := hm x hx
    have h₁ : 1 ≤ A x := by
      unfold A
      exact Real.one_le_sqrt.mpr (by simp; positivity)
    refine ⟨h₁,(div_le_iff₀ (by positivity : 0 < S^16)).mp ?_⟩
    calc
      _ ≤ A x ^ 2 := by rw [e x hx]; linarith
      _ ≤ A x ^ 4 := pow_le_pow_right₀ h₁ (by decide)
  · calc
      _ = ∑ x ∈ s, (mass x + mass x * moment x / S^16) := by
        refine sum_congr rfl fun x hx => ?_
        rw [e x hx,mul_add,mul_one,mul_div_assoc]
      _ ≤ 1+B := by
        rw [sum_add_distrib,hunit,← sum_div]
        exact add_le_add_right ((div_le_iff₀ (by positivity)).mpr hb) _

end Window.Pairs
