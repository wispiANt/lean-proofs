module

public import Low335

@[expose] public section

noncomputable section
open Classical SimpleGraph Matrix
namespace Trees335.Odd
variable {V : Type} [Fintype V] [DecidableEq V] {C : Set V} {s : ℕ}
    (x : Option (Fin s) ≃ C) (G : SimpleGraph V)

def pivot (a : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j => residual G C a (x (some i)) (x (some j)) -
    residual G C a (x (some i)) (x none) * residual G C a (x (some j)) (x none) /
      (a^2 - outside C G (x none))

theorem res_diag (C : Set V) (a : ℝ) (i : C) :
    residual G C a i i = a^2 - outside C G i := by
  simp [residual,internal,adj,adjMatrix_apply,gram_diag]

def reorder (s : ℕ) : (Fin s ⊕ Unit) ≃ Option (Fin s) where
  toFun := Sum.elim some (fun _ => none)
  invFun := fun i => match i with | some j => .inl j | none => .inr ()
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro (_|i) <;> rfl

private theorem neg_roots {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (h : A.IsHermitian) (k : ℕ) : negDim A k ↔ k ≤ (A.charpoly.roots.filter (· < 0)).card := by
  rw [negDim_eigen h, h.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map, Fintype.card_subtype]
  simp
  rfl

theorem pivot_count {a : ℝ} (ha : 0 < a^2 - outside C G (x none)) (k : ℕ) :
    negDim (residual G C a) k ↔ negDim (pivot x G a) k := by
  let R := residual G C a
  let E := (reorder s).trans x
  let B : Matrix (Fin s) Unit ℝ := Matrix.of fun i _ => R (x (some i)) (x none)
  let A : Matrix (Fin s) (Fin s) ℝ := R.submatrix (x ∘ some) (x ∘ some)
  let b := a^2 - outside C G (x none)
  have herm : R.IsHermitian := residual_hermitian G C a
  have re : negDim R k ↔ negDim (R.submatrix E E) k := by
    rw [neg_roots herm, neg_roots (herm.submatrix E)]
    have e : (R.submatrix E E).charpoly = R.charpoly := charpoly_reindex E.symm R
    rw [e]
  have eq : R.submatrix E E = fromBlocks A B Bᵀ (b • (1 : Matrix Unit Unit ℝ)) := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · change R (x none) (x (some j)) = R (x (some j)) (x none)
      simpa using herm.apply (x (some j)) (x none)
    · change R (x none) (x none) = (b • (1 : Matrix Unit Unit ℝ)) i j
      simp [R,res_diag,b]
  rw [re, eq, scalar_pivot _ _ _ ha]
  apply Eq.to_iff
  apply congrArg (fun M => negDim M k)
  ext i j
  simp [A,B,pivot,Matrix.mul_apply,R,div_eq_mul_inv,mul_comm]

end Trees335.Odd
