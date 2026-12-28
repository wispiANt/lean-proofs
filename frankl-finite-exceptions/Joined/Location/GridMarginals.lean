module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Joined.Location.EmbeddingGrid

@[expose] public section

namespace Window.Location

open Finset

private theorem sum_fin_product_grid (l M : ℕ) (f : Fin l → Fin M → ℕ) :
    (∑ v : Fin (l*M), f v.divNat v.modNat) = ∑ i : Fin l, ∑ j : Fin M, f i j := by
  exact (Fintype.sum_equiv finProdFinEquiv.symm _ (fun z => f z.1 z.2) fun _ => rfl).trans
    (Fintype.sum_prod_type (fun z : Fin l × Fin M => f z.1 z.2))

private theorem grid_source_sum (l M : ℕ) (f : ℕ → ℕ) :
    (∑ iv : Fin l × Fin (l*M), f (embeddingSourceGrid iv.1 iv.2)) =
      l * ∑ x : Fin (l*M), f x.val := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin l) :
      (∑ v : Fin (l*M), f (embeddingSourceGrid i v)) =
        l * ∑ u : Fin M, f (M*i.val+u.val) := by
    let e : Fin (l*M) ≃ Fin (M*l) := finCongr (Nat.mul_comm l M)
    have hEq : (∑ v : Fin (l*M), f (embeddingSourceGrid i v)) =
        ∑ v : Fin (M*l), f (M*i.val+v.divNat.val) :=
      Fintype.sum_equiv e _ _ fun v => rfl
    rw [hEq,sum_fin_product_grid M l (fun u _ => f (M*i.val+u.val))]
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id,← mul_sum]
  simp_rw [h,← mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type (fun z : Fin l × Fin M => f (M*z.1.val+z.2.val))]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => by
    dsimp [finProdFinEquiv]
    rw [Nat.add_comm]

private theorem grid_target_sum {l M : ℕ} (R : Fin l ↪o Fin M) (f : ℕ → ℕ) :
    (∑ iv : Fin l × Fin (l*M), f (embeddingTargetGrid R iv.1 iv.2)) =
      M * ∑ j ∈ (Finset.univ : Row l).map R.toEmbedding, ∑ u : Fin l, f (l*j.val+u.val) := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin l) :
      (∑ v : Fin (l*M), f (embeddingTargetGrid R i v)) =
        M * ∑ u : Fin l, f (l*(R i).val+u.val) := by
    change (∑ v : Fin (l*M), f (l*(R i).val+v.divNat.val)) = _
    rw [sum_fin_product_grid l M (fun u _ => f (l*(R i).val+u.val))]
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id,← mul_sum]
  simp_rw [h,mul_sum,Finset.sum_map]
  rfl


private theorem retained_label_linear_sum (l M : ℕ) (hl : 0 < l) (f : Fin M → ℕ) :
    (∑ I ∈ slice M l, ∑ j ∈ I, f j) = (M-1).choose (l-1) * ∑ j, f j := by
  classical
  calc
    _ = ∑ I ∈ slice M l, ∑ j : Fin M, if j ∈ I then f j else 0 := by
      apply sum_congr rfl
      intro I _
      rw [← sum_filter]
      simp
    _ = ∑ j : Fin M, ((slice M l).filter (fun I => j ∈ I)).card * f j := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      have he : ∀ I : Row M, j ∈ I ↔ ({j}:Row M) ⊆ I := fun _ => singleton_subset_iff.symm
      simp_rw [he]
      unfold slice
      rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simpa using Nat.succ_le_of_lt hl),
        card_singleton,card_univ,Fintype.card_fin]

/-- The two projections of the uniform finite grid coupling have
exactly the same grid marginal. -/
theorem retained_grid_marginals {l M : ℕ} (hl : 0 < l) (hlM : l ≤ M) (f : ℕ → ℕ) :
    (∑ _I ∈ (slice M l).attach,
      ∑ iv : Fin l × Fin (l*M), f (embeddingSourceGrid iv.1 iv.2)) =
      (∑ I ∈ (slice M l).attach,
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      ∑ iv : Fin l × Fin (l*M), f (embeddingTargetGrid R iv.1 iv.2)) := by
  let F (j : Fin M) := ∑ u : Fin l, f (l*j.val+u.val)
  let C := ∑ z : Fin (l*M), f z.val
  have hC : (∑ j, F j) = C := by
    dsimp only [F,C]
    rw [← Fintype.sum_prod_type (fun z : Fin M × Fin l => f (l*z.1.val+z.2.val))]
    let e : Fin M × Fin l ≃ Fin (l*M) := finProdFinEquiv.trans (finCongr (Nat.mul_comm M l))
    exact Fintype.sum_equiv e _ _ fun z => by dsimp [e,finProdFinEquiv]; rw [Nat.add_comm]
  have ht :
      (∑ I ∈ (slice M l).attach,
        let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
        ∑ iv : Fin l × Fin (l*M), f (embeddingTargetGrid R iv.1 iv.2)) =
      M * ∑ I ∈ slice M l, ∑ j ∈ I, F j := by
    rw [mul_sum, ← sum_attach (slice M l) (fun I => M * ∑ j ∈ I, F j)]
    refine sum_congr rfl fun I _ => ?_
    dsimp only
    rw [grid_target_sum,map_orderEmbOfFin_univ]
  rw [ht, retained_label_linear_sum l M hl, hC]
  simp only [grid_source_sum, card_attach, sum_const,nsmul_eq_mul]
  unfold slice
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  change M.choose l * (l*C) = M * ((M-1).choose (l-1)*C)
  have hM : 0 < M := hl.trans_le hlM
  have hc := Nat.add_one_mul_choose_eq (M-1) (l-1)
  rw [Nat.sub_add_cancel (show 1 ≤ M by omega), Nat.sub_add_cancel (show 1 ≤ l by omega)] at hc
  rw [← mul_assoc,← mul_assoc,hc]

end Window.Location
