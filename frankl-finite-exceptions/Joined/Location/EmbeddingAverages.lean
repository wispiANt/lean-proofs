module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic
public import Joined.Location.EmbeddingGrid

@[expose] public section

namespace Window.Location

open Finset

/-- The means on the two meshes obtained from the grid of l*M subcells. -/
noncomputable def sourceMeshMean {l M : ℕ} (w : ℕ → ℝ) (i : Fin l) : ℝ :=
  (∑ j : Fin M, w (M*i.val+j.val)) / M

noncomputable def targetMeshMean {l M : ℕ} (w : ℕ → ℝ) (j : Fin M) : ℝ :=
  (∑ i : Fin l, w (l*j.val+i.val)) / l

private theorem sum_grid_fiber {A : Type*} [AddCommMonoid A] (l M : ℕ) (f : Fin l → A) :
    (∑ v : Fin (l*M), f v.divNat) = M • ∑ i : Fin l, f i := by
  have h := Fintype.sum_equiv (@finProdFinEquiv l M).symm (fun v => f v.divNat)
    (fun z : Fin l × Fin M => f z.1) (fun _ => rfl)
  rw [h, Fintype.sum_prod_type (fun z : Fin l × Fin M => f z.1)]
  simp only [sum_const, card_univ, Fintype.card_fin, Finset.smul_sum]

theorem source_grid_mean {l M : ℕ} (hl : 0 < l) (hM : 0 < M)
    (w : ℕ → ℝ) (i : Fin l) :
    (∑ v : Fin (l*M), w (embeddingSourceGrid i v))/((l*M : ℕ) : ℝ) =
      sourceMeshMean (M := M) w i := by
  let e : Fin (l*M) ≃ Fin (M*l) := finCongr (Nat.mul_comm l M)
  have he : (∑ v : Fin (l*M), w (embeddingSourceGrid i v)) =
      (∑ v : Fin (M*l), w (M*i.val+v.divNat.val)) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [he, sum_grid_fiber M l (fun u => w (M*i.val+u.val)), nsmul_eq_mul]
  unfold sourceMeshMean
  push_cast
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  field_simp

theorem target_grid_mean {l M : ℕ} (hl : 0 < l) (hM : 0 < M)
    (R : Fin l ↪o Fin M) (w : ℕ → ℝ) (i : Fin l) :
    (∑ v : Fin (l*M), w (embeddingTargetGrid R i v))/((l*M : ℕ) : ℝ) =
      targetMeshMean (l := l) w (R i) := by
  change (∑ v : Fin (l*M), w (l*(R i).val+v.divNat.val))/((l*M : ℕ) : ℝ) = _
  rw [sum_grid_fiber l M (fun u => w (l*(R i).val+u.val)), nsmul_eq_mul]
  unfold targetMeshMean
  push_cast
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  field_simp

/-- Jensen's inequality at a fixed source cell and fixed embedding. -/
theorem mesh_mean_change_le_grid_change {l M : ℕ} (hl : 0 < l) (hM : 0 < M)
    (R : Fin l ↪o Fin M) (w : ℕ → ℝ) (i : Fin l) :
    (sourceMeshMean (M := M) w i - targetMeshMean (l := l) w (R i))^2 ≤
      (∑ v : Fin (l*M), (w (embeddingSourceGrid i v) - w (embeddingTargetGrid R i v))^2)/
        ((l*M : ℕ) : ℝ) := by
  rw [← source_grid_mean hl hM, ← target_grid_mean hl hM, ← sub_div, ← sum_sub_distrib, div_pow]
  have hN : (0:ℝ) < (l*M : ℕ) := by exact_mod_cast Nat.mul_pos hl hM
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (l*M))))
    (f := fun v => w (embeddingSourceGrid i v)-w (embeddingTargetGrid R i v))
  rw [card_univ,Fintype.card_fin] at h
  rw [div_le_div_iff₀ (sq_pos_of_pos hN) hN]
  exact (mul_le_mul_of_nonneg_right h hN.le).trans_eq (by ring)


/-- The two mesh means preserve the integral of the common grid score. -/
theorem source_mesh_integral {l M : ℕ} (w : ℕ → ℝ) :
    (∑ i : Fin l, sourceMeshMean (M := M) w i) =
      (∑ j ∈ range (l*M), w j)/M := by
  unfold sourceMeshMean
  rw [← sum_div,← Fintype.sum_prod_type (fun z : Fin l × Fin M => w (M*z.1.val+z.2.val)),
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun z => by
    dsimp [finProdFinEquiv]
    rw [Nat.add_comm]

theorem target_mesh_integral {l M : ℕ} (w : ℕ → ℝ) :
    (∑ j : Fin M, targetMeshMean (l := l) w j) =
      (∑ j ∈ range (l*M), w j)/l := by
  unfold targetMeshMean
  rw [← sum_div,← Fintype.sum_prod_type (fun z : Fin M × Fin l => w (l*z.1.val+z.2.val)),
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  let e : Fin M × Fin l ≃ Fin (l*M) := finProdFinEquiv.trans (finCongr (Nat.mul_comm M l))
  exact Fintype.sum_equiv e _ _ fun z => by dsimp [e,finProdFinEquiv]; rw [Nat.add_comm]

theorem target_mesh_square_sum {l M : ℕ} (hl : 0 < l) (w : ℕ → ℝ) :
    (∑ j : Fin M, (targetMeshMean (l := l) w j)^2) ≤
      (∑ j ∈ range (l*M), (w j)^2)/l := by
  have hL : (0:ℝ) < l := by exact_mod_cast hl
  let f (j : Fin M) (i : Fin l) := w (l*j.val+i.val)
  have h (j : Fin M) : (targetMeshMean (l := l) w j)^2 ≤ (∑ i, (f j i)^2)/l := by
    unfold targetMeshMean
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hL) hL]
    have hh := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f j)
    simp only [card_univ,Fintype.card_fin] at hh
    exact (mul_le_mul_of_nonneg_right hh hL.le).trans_eq (by ring)
  refine (sum_le_sum fun j _ => h j).trans_eq ?_
  rw [← sum_div,← Fintype.sum_prod_type (fun z : Fin M × Fin l => (f z.1 z.2)^2),
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  let e : Fin M × Fin l ≃ Fin (l*M) := finProdFinEquiv.trans (finCongr (Nat.mul_comm M l))
  exact Fintype.sum_equiv e _ _ fun z => by dsimp [f,e,finProdFinEquiv]; rw [Nat.add_comm]

end Window.Location
