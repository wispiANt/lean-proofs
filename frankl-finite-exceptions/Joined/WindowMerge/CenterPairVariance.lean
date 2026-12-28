module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.ReferencePairVariance

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Centering the off-diagonal pair kernel reduces its square-moment sum,
preserves symmetry, and leaves the diagonal entries at zero. -/
theorem center_pair_kernel {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → ℝ) (hf : ∀ i, f i i = 0) (hN : 1 < Fintype.card α) :
    let N := (Fintype.card α : ℝ)
    let mu := (∑ i, ∑ j, f i j)/(N*(N-1))
    let g := fun i j => if i = j then 0 else f i j - mu
    (∑ i, ∑ j, g i j) = 0 ∧ (∑ i, ∑ j, (g i j)^2) ≤ ∑ i, ∑ j, (f i j)^2 := by
  intro N mu g
  have hn : 1 < N := by
    dsimp [N]
    exact_mod_cast hN
  have hpos : 0 < N*(N-1) := mul_pos (by linarith) (by linarith)
  have hmu : (∑ i, ∑ j, f i j) = N*(N-1)*mu := by
    dsimp only [mu]
    field_simp
  have hfull (q : α → α → ℝ) (hq : ∀ i, q i i = 0) :
      (∑ i, ∑ j, q i j) = ∑ i, ∑ j ∈ Finset.univ.erase i, q i j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_erase_add Finset.univ (q i) (Finset.mem_univ i), hq, add_zero]
  have hconst (x : ℝ) : (∑ i : α, ∑ _ ∈ Finset.univ.erase i, x) = N*(N-1)*x := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
    change N*((N-1)*x) = _
    ring
  have hg (i : α) : g i i = 0 := ite_eq_left rfl
  have hg' (i j : α) (hj : j ∈ Finset.univ.erase i) : g i j = f i j-mu :=
    ite_eq_right (Finset.mem_erase.mp hj).1.symm
  constructor
  · rw [hfull g hg]
    simp_rw [Finset.sum_congr rfl (hg' _), Finset.sum_sub_distrib, hconst,
      ← hfull f hf, hmu, sub_self]
  · have hsq :
        (∑ i, ∑ j, (g i j)^2) =
          (∑ i, ∑ j, (f i j)^2) - N*(N-1)*mu^2 := by
      rw [hfull (fun i j => (g i j)^2) (fun i => by rw [hg]; norm_num)]
      have he (i j : α) (hj : j ∈ Finset.univ.erase i) :
          (g i j)^2 = (f i j)^2 - (2*mu)*f i j + mu^2 := by
        rw [hg' i j hj]
        ring
      simp_rw [Finset.sum_congr rfl (he _), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hconst]
      rw [← hfull f hf, ← hfull (fun i j => (f i j)^2) (fun i => by rw [hf]; norm_num), hmu]
      ring
    rw [hsq]
    exact sub_le_self _ (mul_nonneg hpos.le (sq_nonneg _))

/-- Subtracting the uniform off-diagonal mean gives a variance bound for
the sum of any symmetric pair score. -/
theorem reference_raw_pair_sum_variance {K : ℕ} {I O α : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [Fintype α] [DecidableEq α]
    [Nonempty (PoolPositions K I O ≃ α)] (S : Finset (Fin K))
    (f : α → α → ℝ) (hsym : ∀ i j, f i j = f j i) (hf : ∀ i, f i i = 0)
    (hN : 4 ≤ Fintype.card α) :
    let N := (Fintype.card α : ℝ)
    let mu := (∑ i, ∑ j, f i j)/(N*(N-1))
    referenceMean (fun p : PoolPositions K I O ≃ α =>
      ((∑ i ∈ S, f (p (Sum.inl (Sum.inl i))) (p (Sum.inr (Sum.inl i)))) - S.card*mu)^2) ≤
        2*S.card*((∑ i, ∑ j, (f i j)^2)/(N*(N-1))) := by
  intro N mu
  let g : α → α → ℝ := fun i j => if i = j then 0 else f i j-mu
  obtain ⟨hcenter, hsquare⟩ := center_pair_kernel f hf (by omega)
  change (∑ i, ∑ j, g i j) = 0 at hcenter
  change (∑ i, ∑ j, (g i j)^2) ≤ ∑ i, ∑ j, (f i j)^2 at hsquare
  have hsym' (i j : α) : g i j = g j i := by
    by_cases h : i = j
    · subst j
      rfl
    · simp [g, h, Ne.symm h, hsym i j]
  have hdiag (i : α) : g i i = 0 := ite_eq_left rfl
  have heq (p : PoolPositions K I O ≃ α) :
      (∑ i ∈ S, g (p (Sum.inl (Sum.inl i))) (p (Sum.inr (Sum.inl i)))) =
      (∑ i ∈ S, f (p (Sum.inl (Sum.inl i))) (p (Sum.inr (Sum.inl i)))) - S.card*mu := by
    have hne (i : Fin K) :
        p (Sum.inl (Sum.inl i)) ≠ p (Sum.inr (Sum.inl i)) := p.injective.ne Sum.inl_ne_inr
    simp only [g, hne, ite_false, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp_rw [← heq]
  have hn : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  refine (reference_pair_sum_variance S g hsym' hdiag hcenter hN).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right hsquare (mul_nonneg (by linarith) (by linarith))

end
end WindowMerge
