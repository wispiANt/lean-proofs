module

public import Shen.Tiling
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace BrualdiShen.Matching
open Finset
variable {m n : ℕ} {A : Board m n} (P : Matching A)

theorem divergence (i : Fin m) : ∑ j, P.skew i j = ∑ x, A i x := by
  unfold skew weight
  rw [sum_comm]
  simp

theorem leaf (hA : Balanced A) (i a : Fin m) (h : ∀ j, j ≠ a → P.skew i j = 0) :
    ∀ j, P.skew i j = 0 := by
  intro j
  by_cases he : j = a
  · subst j
    rw [← sum_eq_single (s := univ) a (fun b _ hb => h b hb) (by simp), P.divergence, hA.rows]
  · exact h j he

/-- After internal and nonanchor correction every nonanchor has at most
one possible neighbor. Peel all of them, then the two centers. -/
theorem double_star (hA : Balanced A) (a b : Fin m)
    (h : ∀ i, i ≠ a → i ≠ b → ∃ c, ∀ j, j ≠ c → P.skew i j = 0) :
    ∀ i j, P.skew i j = 0 := by
  have leaves (i) (ha : i ≠ a) (hb : i ≠ b) : ∀ j, P.skew i j = 0 := by
    obtain ⟨c,hc⟩ := h i ha hb
    exact P.leaf hA i c hc
  have diag (i) : P.skew i i = 0 := by
    have := P.skew_antisymm i i
    omega
  have center (i) : i = a ∨ i = b → ∀ j, P.skew i j = 0 := by
    rintro (rfl | rfl)
    · apply P.leaf hA i b
      intro j hj
      by_cases he : j = i
      · exact he.symm ▸ diag i
      rw [P.skew_antisymm, leaves j he hj, neg_zero]
    · apply P.leaf hA i a
      intro j hj
      by_cases he : j = i
      · exact he.symm ▸ diag i
      rw [P.skew_antisymm, leaves j hj he, neg_zero]
  intro i
  by_cases ha : i = a
  · exact center i (.inl ha)
  by_cases hb : i = b
  · exact center i (.inr hb)
  exact leaves i ha hb

end BrualdiShen.Matching
