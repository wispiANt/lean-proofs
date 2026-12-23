module

public import BalanWang.Defs

@[expose] public section

/-!
# The least singular value

Checks on the definitions of `Defs.lean`: `sigmaLast M` is the minimum of `‖M x‖` over unit
vectors, and `tau` is attained. Then the lower bound used in the disproof.
-/

open scoped InnerProductSpace

namespace BalanWang

variable {n : ℕ}

theorem inner_toEuclideanLin_transpose (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin M.transpose x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin M y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A unit vector at which the least singular value is attained. -/
theorem exists_norm_eq_sigmaLast (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖Matrix.toEuclideanLin M x‖ = sigmaLast M := by
  set T := Matrix.toEuclideanLin M with hT
  have hlt : n - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨v, hv⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hlt).exists_hasEigenvector
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.2
  have hsq : ‖T v‖ ^ 2 = (T.singularValues (n - 1) * ‖v‖) ^ 2 := by
    have h1 : ⟪(LinearMap.adjoint T ∘ₗ T) v, v⟫_ℝ = ‖T v‖ ^ 2 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [← h1, hv.apply_eq_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp; ring
  have hnorm : ‖T v‖ = T.singularValues (n - 1) * ‖v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _))).1 hsq
  refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0], ?_⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, hnorm]
  unfold sigmaLast
  rw [← hT]
  field_simp

/-- The least singular value bounds `‖M x‖` from below. -/
theorem sigmaLast_mul_norm_le (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sigmaLast M * ‖x‖ ≤ ‖Matrix.toEuclideanLin M x‖ := by
  set T := Matrix.toEuclideanLin M with hT
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hsym := T.isSymmetric_adjoint_comp_self
  set b := hsym.eigenvectorBasis hfin
  have hkey : ‖T x‖ ^ 2 = ∑ i, hsym.eigenvalues hfin i * ⟪b i, x⟫_ℝ ^ 2 := by
    have h1 : ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫_ℝ = ‖T x‖ ^ 2 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rw [← h1, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsym (b i) x, hsym.apply_eigenvectorBasis hfin i, ← real_inner_comm x (b i)]
    simp [real_inner_smul_left, b]; ring
  have hx : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right x]; simp
  have hle : (sigmaLast M * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [mul_pow, hx, hkey, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← T.sq_singularValues_fin hfin i]
    exact pow_le_pow_left₀ (T.singularValues_nonneg _)
      (T.singularValues_antitone (by omega)) 2
  exact le_of_sq_le_sq hle (norm_nonneg _)

/-- `sigmaLast M` is the minimum of `‖M x‖` over unit vectors `x`. -/
theorem isLeast_sigmaLast (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧
      ‖Matrix.toEuclideanLin M x‖ = r} (sigmaLast M) := by
  refine ⟨exists_norm_eq_sigmaLast hn M, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  simpa [hx] using sigmaLast_mul_norm_le hn M x

/-- If `c ‖x‖ ≤ ‖Mᵀ x‖` for every `x`, then `c ≤ σ_n(M)`. -/
theorem le_sigmaLast_of_transpose (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ≤ ‖Matrix.toEuclideanLin M.transpose x‖) : c ≤ sigmaLast M := by
  obtain ⟨x, hx, hxs⟩ := exists_norm_eq_sigmaLast hn M
  have hinj : Function.Injective (Matrix.toEuclideanLin M.transpose) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have := h y
    rw [hy, norm_zero] at this
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg y])
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.1 hinj) x
  have h1 : (1 : ℝ) = ⟪y, Matrix.toEuclideanLin M x⟫_ℝ := by
    rw [← inner_toEuclideanLin_transpose, hy, real_inner_self_eq_norm_sq, hx, one_pow]
  have h2 := real_inner_le_norm y (Matrix.toEuclideanLin M x)
  have h3 := h y
  rw [hy, hx] at h3
  rw [← hxs]
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (Matrix.toEuclideanLin M x))
  nlinarith [norm_nonneg (Matrix.toEuclideanLin M x)]

instance {k : ℕ} : Nonempty {S : Finset (Fin (n + k)) // S.card = n} := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n + k))))
    (n := n) (by simp)
  exact ⟨⟨S, hS⟩⟩

/-- The infimum defining `tau` is a minimum. -/
theorem exists_tau_eq {k : ℕ} (F : Matrix (Fin n) (Fin (n + k)) ℝ) :
    ∃ S : {S : Finset (Fin (n + k)) // S.card = n},
      sigmaLast (columnSubmatrix F S.1 S.2) = tau F :=
  exists_eq_ciInf_of_finite

theorem tau_le {k : ℕ} (F : Matrix (Fin n) (Fin (n + k)) ℝ) (S : Finset (Fin (n + k)))
    (hS : S.card = n) : tau F ≤ sigmaLast (columnSubmatrix F S hS) :=
  ciInf_le (Set.finite_range _).bddBelow (⟨S, hS⟩ : {S : Finset (Fin (n + k)) // S.card = n})

end BalanWang
