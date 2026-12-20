module

public import Bounds335
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

@[expose] public section

/-! Locate a low hub by entrywise spectral comparison with the diagonal part. -/
noncomputable section
open Matrix Polynomial Classical SimpleGraph
namespace Trees335

/-- If a Hermitian matrix is not negative definite, a diagonal entry cannot be
too negative compared to an entrywise bound on the off-diagonal part. -/
theorem low_diagonal {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (herm : A.IsHermitian) (hn : ¬negDim A (Fintype.card I))
    {ε : ℝ} (he : 0 ≤ ε) (off : ∀ i j, i ≠ j → |A i j| ≤ ε) :
    ∃ i, -(Fintype.card I * ε) ≤ A i i := by
  by_contra! bad
  apply hn
  let d := fun i => A i i
  have D : (diagonal d).IsHermitian := by simp [Matrix.IsHermitian]
  have bound (i j : I) : ‖A i j - diagonal d i j‖ ≤ ε := by
    by_cases eq : i = j
    · subst j
      simpa [d] using he
    · simpa [eq] using off i j eq
  have neg (i : I) : herm.eigenvalues i < 0 := by
    have e : D.eigenvalues i ∈ (diagonal d).charpoly.roots := by
      rw [D.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ _, by simp⟩
    have eq : (diagonal d).charpoly.roots = Finset.univ.val.map d := by
      rw [charpoly_diagonal, Polynomial.roots_prod]
      · simp only [roots_X_sub_C, Multiset.bind_singleton]
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
    rw [eq] at e
    obtain ⟨j,_,val⟩ := Multiset.mem_map.mp e
    have pert : |herm.eigenvalues i - D.eigenvalues i| ≤ Fintype.card I * ε :=
      herm.abs_eigenvalues₀_sub_le_of_entry_le D bound
        ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
    change A j j = _ at val
    linarith [(abs_le.mp pert).2,bad j]
  rw [negDim_eigen herm, Fintype.card_subtype]
  simp [neg]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem residual_hermitian (G : SimpleGraph V) (C : Set V) (a : ℝ) :
    (residual G C a).IsHermitian := by
  have f : (internal G C).IsHermitian := (adj_hermitian G).submatrix Subtype.val
  have b : (incidence C G * (incidence C G)ᵀ).IsHermitian := by
    simpa using isHermitian_mul_conjTranspose_self (incidence C G)
  exact ((isHermitian_one.smul (star_trivial (a^2))).sub (f.smul (star_trivial a))).sub b

theorem residual_off (C : Set V) (tree : G.IsTree) {a : ℝ} (ha : 0 ≤ a)
    (i j : C) (ne : i ≠ j) : |residual G C a i j| ≤ a+1 := by
  have e : (shared C G i j : ℝ) ≤ 1 := by
    exact_mod_cast shared_le_one C tree.isAcyclic ne
  have z := Nat.cast_nonneg (α := ℝ) (shared C G i j)
  simp only [residual, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne ne,
    gram_entry, internal, Matrix.submatrix_apply, adj, adjMatrix_apply, smul_eq_mul]
  rw [abs_le]
  split <;> constructor <;> linarith

theorem exists_low_hub (C : Set V) (tree : G.IsTree) (cover : G.IsVertexCover C)
    {s : ℕ} (size : Fintype.card C = s+1) {x : ℝ} (hx : 0 < x)
    (big : Fintype.card C * (Real.sqrt (2*x)+1) ≤ x/2)
    (low : ∀ i : ℕ, s ≤ i → ((positives G)[i]?.getD 0)^2 ≤ 2*x) :
    ∃ i : C, (outside C G i : ℝ) ≤ 5*x/2 := by
  let a := Real.sqrt (2*x)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have sq : a^2 = 2*x := Real.sq_sqrt (by linarith)
  have hn : ¬negDim (residual G C a) (Fintype.card C) := by
    rw [residual_count C cover ha, size]
    have upper := filter_bound (positives G) s a fun i hi => by
      by_contra! h
      nlinarith [low i hi]
    exact Nat.not_succ_le_self s ∘ (fun h => h.trans upper)
  obtain ⟨i,bound⟩ := low_diagonal (residual_hermitian G C a) hn
    (by linarith : (0:ℝ) ≤ a+1) (residual_off C tree ha.le)
  refine ⟨i,?_⟩
  have diag : residual G C a i i = 2*x - (outside C G i : ℝ) := by
    simp [residual, internal, adj, adjMatrix_apply, gram_diag, sq]
  rw [diag] at bound
  change Fintype.card C * (a+1) ≤ x/2 at big
  linarith

end Trees335
