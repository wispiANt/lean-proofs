module

public import Joined.First45.Hyper

@[expose] public section

/-! An exact finite expansion for the first limit in the diverging-deficit case. -/

open Finset First45 LastStretch
open scoped BigOperators

namespace Bounded45

/-- Expand the product over the sample into inclusion events of its subsets. -/
theorem uniformProduct_expansion (S : Finset ℕ) (d : ℕ) (z : ℕ → ℝ) :
    avg S d (fun X => ∏ x ∈ X, (1 + z x)) =
      ∑ A ∈ S.powerset, if A.card ≤ d then
        ((S.card - A.card).choose (d - A.card) : ℝ) / S.card.choose d * ∏ x ∈ A, z x else 0 := by
  classical
  have hexpand (X : Finset ℕ) (hX : X ∈ S.powersetCard d) :
      (∏ x ∈ X, (1 + z x)) =
        ∑ A ∈ S.powerset, if A ⊆ X then ∏ x ∈ A, z x else 0 := by
    have hsub := (mem_powersetCard.mp hX).1
    rw [prod_one_add, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext A
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h.trans hsub, h⟩, And.right⟩
  unfold avg
  rw [sum_congr rfl hexpand, sum_comm, sum_div]
  apply sum_congr rfl
  intro A hA
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  split_ifs with hAd
  · rw [card_super (mem_powerset.mp hA) hAd]
    ring
  · rw [card_super_zero (Nat.lt_of_not_ge hAd)]
    simp

/-- In particular the product factors may be the exponentials of the
individual sampled weights. No limiting measure is needed for the identity. -/
theorem uniformLaplace_expansion (S : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) (u : ℝ) :
    avg S d (fun X => Real.exp (-u * ∑ x ∈ X, w x)) =
      ∑ A ∈ S.powerset, if A.card ≤ d then
        ((S.card - A.card).choose (d - A.card) : ℝ) / S.card.choose d *
          ∏ x ∈ A, (Real.exp (-u * w x) - 1) else 0 := by
  rw [← uniformProduct_expansion]
  apply avg_congr
  intro X _ _
  rw [mul_sum, Real.exp_sum]
  apply prod_congr rfl
  intro x _
  ring

end Bounded45
