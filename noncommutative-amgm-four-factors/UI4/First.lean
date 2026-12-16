module
public import UI4.Comparison

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4
noncomputable section
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {X : Mat d K}

lemma first (h : X.IsHermitian) : kyFanNorm X 1 = ‖X‖ := by
  rw [singular_eq h,norm_eig h,ky]
  let f := fun i => |h.eigenvalues i|
  by_cases hk : 1 ≤ Fintype.card d
  · obtain ⟨a,e⟩ := card_eq_one.mp (size f hk)
    rw [fan_eq _ hk,e,sum_singleton]
    have b := best f hk
    rw [e] at b
    refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_)
    · simpa using norm_le_pi_norm (RCLike.ofReal ∘ h.eigenvalues : d → K) a
    rw [Function.comp_apply,RCLike.norm_ofReal]
    by_cases i' : i = a
    · subst i; exact le_rfl
    exact b a (mem_singleton_self _) i (by simpa using i')
  · have c : Fintype.card d = 0 := by omega
    let := Fintype.card_eq_zero_iff.mp c
    simp [fan,pref,Subsingleton.elim (RCLike.ofReal ∘ h.eigenvalues : d → K) 0]

theorem first_comparison (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    kyFanNorm (F₄ A) 1 ≤ rate n * kyFanNorm (S A ^ 4) 1 ∧
    (kyFanNorm (F₄ A) 1 = rate n * kyFanNorm (S A ^ 4) 1 ↔ Extremal A) := by
  have a : IsSelfAdjoint (S A) := sHerm ha
  have b : ‖S A ^ 4‖ = ‖S A‖ ^ 4 := a.norm_pow_two_pow 2
  rw [first (hermF ha),first (fourthHerm ha),b]
  exact norm_and_equality hn ha

end
end UI4
