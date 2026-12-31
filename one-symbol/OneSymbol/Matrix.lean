module

public import OneSymbol.Partial
public import OneSymbol.Dimension

@[expose] public noncomputable section
namespace OneSymbol
variable {σ α : Type} [Fintype α] {n k : ℕ}

def evaluate (M : Finset (Fin n) → α → RatFun σ) :
    (α → RatFun σ) →ₗ[RatFun σ] Coeff (RatFun σ) n where
  toFun w S := ∑ a, M S a * w a
  map_add' u v := by
    ext S
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext S
    simp [Finset.mul_sum, mul_left_comm]

def derive (i : σ) (M : Finset (Fin n) → α → RatFun σ) :=
  fun S a => diff i (M S a)

theorem kernel_step (i : σ) (M : Finset (Fin n) → α → RatFun σ)
    (w : α → RatFun σ) (h : evaluate M w = 0) :
    evaluate (derive i M) w = -evaluate M (diff i ∘ w) := by
  ext S
  exact diff_kernel i (M S) w (congrFun h S)

/-- In rational basis coordinates indexed by F, it suffices to check
the matrix derivatives, their support and joint separation. The main theorem uses concrete_dimension instead. -/
theorem matrix_bound (F : Finset (Fin n → Fin k))
    (E : Submodule (RatFun σ) (Coeff (RatFun σ) n))
    (M : Index n k → Finset (Fin n) → F → RatFun σ)
    (base : ∀ i, order i = 0 → ∀ w, evaluate (M i) w ∈ E)
    (pred : ∀ i, 0 < order i → ∃ j, order j + 1 = order i ∧
      ∃ t, derive t (M j) = M i)
    (closed : ∀ t i, derive t (M i) = 0 ∨
      ∃ j, order j = order i + 1 ∧ derive t (M i) = M j)
    (supp : ∀ i S, ¬ S ⊆ i.1 → ∀ a, M i S a = 0)
    (sep : ∀ w, (∀ i, evaluate (M i) w = 0) → w = 0) :
    F.card ≤ ∑ U : Finset (Fin n),
      (k - 2) ^ (n - U.card) * Module.finrank (RatFun σ) (restricted E U) := by
  refine dimension_bound F ?_ E (fun i => evaluate (M i)) base ?_ ?_ sep
  · rw [Module.finrank_pi, Fintype.card_coe]
  · intro i hi
    obtain ⟨j,hj,t,ht⟩ := pred i hi
    refine ⟨j,hj,fun w => diff t ∘ w,?_,?_⟩
    · intro w hw
      rw [← ht]
      exact kernel_step t (M j) w hw
    intro a w hw hl
    have h := kernel_step t (M a) w hw
    have hz : evaluate (derive t (M a)) w = 0 := by
      rcases closed t a with he | ⟨b,hb,he⟩
      · rw [he]
        ext S
        simp [evaluate]
      · rw [he]
        exact hl b hb
    exact neg_eq_zero.mp (h.symm.trans hz)
  · intro i w S hS
    simp [evaluate, supp i S hS]

end OneSymbol
