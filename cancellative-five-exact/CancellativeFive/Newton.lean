module

public import CancellativeFive.Shadow

@[expose] public section

/-! Newton identities for `e₁, e₂, e₃` over a finite set. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem esym_zero (A : Finset V) (x : V → ℝ) : esym A 0 x = 1 := by
  simp [esym, powersetCard_zero]

theorem esym_empty (k : ℕ) (x : V → ℝ) : esym ∅ (k + 1) x = 0 := by
  unfold esym
  rw [powersetCard_eq_empty.mpr (by simp)]
  simp

theorem esym_insert {A : Finset V} {j : V} (hj : j ∉ A) (k : ℕ) (x : V → ℝ) :
    esym (insert j A) (k + 1) x = esym A (k + 1) x + x j * esym A k x := by
  unfold esym
  rw [powersetCard_succ_insert hj, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro T hT
    have : j ∉ T := fun h => hj ((mem_powersetCard.mp hT).1 h)
    rw [prod_insert this]
  · intro T hT T' hT' e
    have h1 : j ∉ T := fun h => hj ((mem_powersetCard.mp hT).1 h)
    have h2 : j ∉ T' := fun h => hj ((mem_powersetCard.mp hT').1 h)
    rw [← erase_insert h1, ← erase_insert h2]
    exact congrArg (·.erase j) e
  · rw [disjoint_left]
    intro T hT hT'
    obtain ⟨U, _, rfl⟩ := mem_image.mp hT'
    exact hj ((mem_powersetCard.mp hT).1 (mem_insert_self _ _))

theorem newton (A : Finset V) (x : V → ℝ) :
    esym A 1 x = ∑ i ∈ A, x i ∧
    2 * esym A 2 x = (∑ i ∈ A, x i)^2 - ∑ i ∈ A, x i ^ 2 ∧
    6 * esym A 3 x = (∑ i ∈ A, x i)^3 - 3 * (∑ i ∈ A, x i) * (∑ i ∈ A, x i ^ 2)
      + 2 * ∑ i ∈ A, x i ^ 3 := by
  induction A using Finset.induction_on with
  | empty => simp [esym_empty]
  | insert j A hj ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [esym_insert hj, esym_insert hj, esym_insert hj, esym_zero, sum_insert hj,
      sum_insert hj, sum_insert hj]
    refine ⟨by rw [h1]; ring, by rw [mul_add, h2, h1]; ring, ?_⟩
    rw [mul_add, h3]
    have : 6 * (x j * esym A 2 x) = 3 * x j * (2 * esym A 2 x) := by ring
    rw [this, h2]
    ring

end CancellativeFive.Weighted
