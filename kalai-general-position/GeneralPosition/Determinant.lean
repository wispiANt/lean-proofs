module

public import GeneralPosition.Statements

@[expose] public section

/-! Determinant identities. The extra covector goes first. -/
namespace Cascade
open Matrix
noncomputable section
variable {c : ℕ}

def minorWeight (A : Matrix (Fin c) (Fin (c+1)) ℝ) (j : Fin (c+1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * (A.submatrix id j.succAbove).det

def prependRow (A : Matrix (Fin c) (Fin (c+1)) ℝ) (u : Fin (c+1) → ℝ) :
    Matrix (Fin (c+1)) (Fin (c+1)) ℝ := Matrix.of (Fin.cons (α := fun _ => Fin (c+1) → ℝ) u (fun i => A i))

theorem expandRow (A : Matrix (Fin c) (Fin (c+1)) ℝ) (u : Fin (c+1) → ℝ) :
    (prependRow A u).det = ∑ j, minorWeight A j * u j := by
  rw [det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (prependRow A u).submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
    ext
    simp [prependRow]
  rw [he, mul_right_comm]
  simp [minorWeight, prependRow]

theorem minor_balance (A : Matrix (Fin c) (Fin (c+1)) ℝ) :
    ∑ j, minorWeight A j • Aᵀ j = 0 := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply, Pi.zero_apply]
  rw [← expandRow A (A i)]
  exact det_zero_of_row_eq (Fin.succ_ne_zero i) (by ext; simp [prependRow])

theorem wall_cancel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (j : ι) (v : κ → ι → ℝ) (hv : ∑ i, v i = 0) :
    ∑ i, (M.updateCol j (v i)).det = 0 := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => (M.updateCol j x).det
      map_add' := det_updateCol_add M j
      map_smul' := fun a x => det_updateCol_smul M j a x }
  change ∑ i, L (v i) = 0
  rw [← map_sum, hv, map_zero]

/-- A circuit relation determines all maximal minors with one common multiplier. -/
theorem minor_ratio (A : Matrix (Fin c) (Fin (c+1)) ℝ) (w : Fin (c+1) → ℝ)
    (hw : ∑ i, w i = 1) (ha : ∀ k, ∑ i, w i * A k i = 0) (j : Fin (c+1)) :
    minorWeight A j = w j * (prependRow A (fun _ => 1)).det := by
  let M := prependRow A (fun _ => 1)
  have h := det_updateCol_sum M j w
  rw [smul_eq_mul, det_succ_column _ j, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)] at h
  · rw [updateCol_self, submatrix_updateCol_succAbove, Fin.succAbove_zero] at h
    have he : M.submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
      ext
      simp [M, prependRow]
    rw [he] at h
    simpa [M, prependRow, hw, minorWeight] using h
  · intro i _ hi
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    rw [updateCol_self]
    simp [M, prependRow, ha]

theorem circuit_sign (A : Matrix (Fin c) (Fin (c+1)) ℝ) (w : Fin (c+1) → ℝ)
    (hw : ∑ i, w i = 1) (ha : ∀ k, ∑ i, w i * A k i = 0) (hp : ∀ i, 0 < w i) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ j, |minorWeight A j| = ε * minorWeight A j := by
  rcases le_total 0 (prependRow A (fun _ => 1)).det with h | h
  · refine ⟨1, Or.inl rfl, fun j => ?_⟩
    rw [minor_ratio A w hw ha, one_mul, abs_of_nonneg (mul_nonneg (hp j).le h)]
  · refine ⟨-1, Or.inr rfl, fun j => ?_⟩
    rw [minor_ratio A w hw ha, neg_one_mul, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hp j).le h)]

/-- Convert the circuit-indexed balance into the exterior identity at a
fixed block. Continuation to arbitrary blocks is a separate step. -/
theorem exterior_of_balance {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (A : ι → Matrix (Fin c) (Fin (c+1)) ℝ) (v : ι → Fin (c+1) → V)
    (h ε : ι → ℝ) (hε : ∀ i j, |minorWeight (A i) j| = ε i * minorWeight (A i) j)
    (hb : ∑ i, h i • ∑ j, |minorWeight (A i) j| • v i j = 0) (f : V →ₗ[ℝ] ℝ) :
    ∑ i, h i * ε i * (prependRow (A i) (fun j => f (v i j))).det = 0 := by
  have he := congrArg f hb
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, hε] at he
  simpa only [expandRow, Finset.mul_sum, mul_assoc] using he

end
end Cascade
